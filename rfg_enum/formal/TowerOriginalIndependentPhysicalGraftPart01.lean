module
public import SelfcoreWholeOriginalTerminalListingRecovery
public import NumericMultinomialWeights
public import LevelReturnShooterCoordinates
public import LevelNamedReturnCoordinateTables
public import FiniteWeightedObservationExt
public import LevelReducedReturnNativeTables

@[expose] public section
namespace ReducibleFlow.Formal
open Classical
universe u
/-! Independent physical subtree graft/extraction with full parent return recovery,
exterior profiles and derived whole strong/header validity. The actual ancestor
frame and full minimum-exit signature are recovered; whole marked/core acceptance is derived for independently accepted grafts. -/
section PhysicalGraft

theorem single_entry_inflation_ENTIRE_singleton_source_row
    {V Q : Type u} {outer : Q → Q → Prop} {owner : V → Q} {entry : Q → V}
    (E F : SingleEntryInflationGraph outer owner entry) (fresh : V)
    (singleton : ∀ a, owner a=owner fresh → a=fresh) (b : V) :
    E.val fresh b ↔ F.val fresh b := by
  have move : ∀ (G H : SingleEntryInflationGraph outer owner entry), G.val fresh b → H.val fresh b := by
    intro G H edge
    have different : owner fresh≠owner b := by
      intro same
      have sameVertex := singleton b same.symm
      exact G.property.1 fresh (sameVertex ▸ edge)
    have target := G.property.2.2.2.1 fresh b edge different
    have projected : quotientRelation H.val owner (owner fresh) (owner b) := by
      rw [H.property.2.2.2.2,← G.property.2.2.2.2]
      exact ⟨different,fresh,b,rfl,rfl,edge⟩
    obtain ⟨_,a,c,ha,hc,hit⟩ := projected
    have source := singleton a ha
    have separated : owner a≠owner c := by rw [ha,hc]; exact different
    have destination := H.property.2.2.2.1 a c hit separated
    have same : c=b := by rw [destination,hc,← target]
    simpa only [source,same] using hit
  exact ⟨move E F,move F E⟩

variable (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
variable (loopless : Loopless (node.returnState state).relation)
abbrev MarkedTowerPhysicalGraftChoices := MarkedTowerVaryingFixedAboveGraphs
  (node.returnState state) loopless (some (markedLevelLabel (node.returnState state) none))

 theorem marked_tower_graft_ENTIRE_fresh_source_row
    (graph : MarkedTowerPhysicalGraftChoices state node loopless)
    (b : (node.returnState state).carrier) :
    graph.val.val none b ↔ (node.returnState state).relation none b := by
  let original := markedTowerLevelGraph (node.returnState state) loopless
  have moved := single_entry_inflation_ENTIRE_singleton_source_row graph.val original none
    (fun a h => (original_tower_return_fresh_fiber state node a).mp h) b
  have same : original.val=(node.returnState state).relation := rfl
  rw [same] at moved
  exact moved

 theorem marked_tower_graft_ENTIRE_fresh_target_column
    (graph : MarkedTowerPhysicalGraftChoices state node loopless)
    (a : (node.returnState state).carrier) :
    graph.val.val a none ↔ (node.returnState state).relation a none := by
  by_cases same : a=none
  · subst a
    exact ⟨fun edge => False.elim (graph.val.property.1 none edge),fun edge => False.elim (loopless none edge)⟩
  · have different : markedLevelLabel (node.returnState state) a≠markedLevelLabel (node.returnState state) none :=
      fun h => same ((original_tower_return_fresh_fiber state node a).mp h)
    have fixed := graph.property a (markedLevelLabel (node.returnState state) none) rfl
    rw [selfcore_original_node_physical_return_entry_fresh state node] at fixed
    have outgoing := marked_tower_outgoing_physical_edge (node.returnState state) loopless a
      (markedLevelLabel (node.returnState state) none)
    rw [selfcore_original_node_physical_return_entry_fresh state node] at outgoing
    exact (and_iff_left different).symm.trans (fixed.trans (outgoing.trans (and_iff_right different)))

noncomputable def markedTowerPhysicalGraftRelation
    (graph : MarkedTowerPhysicalGraftChoices state node loopless) (a b : state.carrier) : Prop :=
  if ha : node.region a then
    if hb : node.region b then graph.val.val (some ⟨a,ha⟩) (some ⟨b,hb⟩)
    else state.relation a b
  else state.relation a b

 theorem marked_tower_graft_ENTIRE_exterior_arcs
    (graph : MarkedTowerPhysicalGraftChoices state node loopless) (a b : state.carrier)
    (outside : ¬node.region a ∨ ¬node.region b) :
    markedTowerPhysicalGraftRelation state node loopless graph a b ↔ state.relation a b := by
  unfold markedTowerPhysicalGraftRelation
  by_cases ha : node.region a
  · have hb : ¬node.region b := outside.resolve_left (not_not_intro ha)
    simp only [dite_eq_left ha,dite_eq_right hb]
  · simp only [dite_eq_right ha]

 theorem marked_tower_graft_ENTIRE_return_graph
    (graph : MarkedTowerPhysicalGraftChoices state node loopless) :
    returnRelation (markedTowerPhysicalGraftRelation state node loopless graph) node.region node.entry=graph.val.val := by
  funext a b
  apply propext
  cases a with
  | none =>
    cases b with
    | none => exact (marked_tower_graft_ENTIRE_fresh_source_row state node loopless graph none).symm
    | some b => exact (marked_tower_graft_ENTIRE_fresh_source_row state node loopless graph (some b)).symm
  | some a =>
    cases b with
    | some b => simp only [returnRelation,markedTowerPhysicalGraftRelation,dite_eq_left a.property,dite_eq_left b.property]
    | none =>
      change (∃ b,¬node.region b ∧ markedTowerPhysicalGraftRelation state node loopless graph a.val b) ↔ graph.val.val (some a) none
      apply Iff.trans _ (marked_tower_graft_ENTIRE_fresh_target_column state node loopless graph (some a)).symm
      change _ ↔ ∃ b,¬node.region b ∧ state.relation a.val b
      exact exists_congr (fun b => and_congr_right (fun outside =>
        marked_tower_graft_ENTIRE_exterior_arcs state node loopless graph a.val b (Or.inr outside)))

def MarkedTowerPhysicalGraftGraphs :=
  {E : state.carrier → state.carrier → Prop //
    (∀ a b, (¬node.region a ∨ ¬node.region b) → (E a b ↔ state.relation a b)) ∧
    ∃ graph : MarkedTowerPhysicalGraftChoices state node loopless,
      returnRelation E node.region node.entry=graph.val.val}

noncomputable def markedTowerPhysicalGraftAssemble
    (graph : MarkedTowerPhysicalGraftChoices state node loopless) :
    MarkedTowerPhysicalGraftGraphs state node loopless :=
  ⟨markedTowerPhysicalGraftRelation state node loopless graph,
    marked_tower_graft_ENTIRE_exterior_arcs state node loopless graph,
    graph,marked_tower_graft_ENTIRE_return_graph state node loopless graph⟩

noncomputable def markedTowerPhysicalGraftExtract
    (E : MarkedTowerPhysicalGraftGraphs state node loopless) :
    MarkedTowerPhysicalGraftChoices state node loopless := Classical.choose E.property.2

 theorem marked_tower_graft_ENTIRE_extraction_return_graph
    (E : MarkedTowerPhysicalGraftGraphs state node loopless) :
    (markedTowerPhysicalGraftExtract state node loopless E).val.val=
      returnRelation E.val node.region node.entry :=
  (Classical.choose_spec E.property.2).symm

 theorem marked_tower_graft_ENTIRE_assemble_extract
    (graph : MarkedTowerPhysicalGraftChoices state node loopless) :
    markedTowerPhysicalGraftExtract state node loopless
      (markedTowerPhysicalGraftAssemble state node loopless graph)=graph := by
  apply Subtype.ext
  apply Subtype.ext
  exact (marked_tower_graft_ENTIRE_extraction_return_graph state node loopless _).trans
    (marked_tower_graft_ENTIRE_return_graph state node loopless graph)

 theorem marked_tower_graft_ENTIRE_extract_assemble
    (E : MarkedTowerPhysicalGraftGraphs state node loopless) :
    markedTowerPhysicalGraftAssemble state node loopless
      (markedTowerPhysicalGraftExtract state node loopless E)=E := by
  apply Subtype.ext
  funext a b
  apply propext
  by_cases ha : node.region a
  · by_cases hb : node.region b
    · change markedTowerPhysicalGraftRelation state node loopless _ a b ↔ E.val a b
      simp only [markedTowerPhysicalGraftRelation,dite_eq_left ha,dite_eq_left hb]
      rw [marked_tower_graft_ENTIRE_extraction_return_graph state node loopless E]
      rfl
    · exact (marked_tower_graft_ENTIRE_exterior_arcs state node loopless _ a b (Or.inr hb)).trans
        (E.property.1 a b (Or.inr hb)).symm
  · exact (marked_tower_graft_ENTIRE_exterior_arcs state node loopless _ a b (Or.inl ha)).trans
      (E.property.1 a b (Or.inl ha)).symm

noncomputable def markedTowerPhysicalGraftLabels :
    LabelIso (MarkedTowerPhysicalGraftChoices state node loopless)
      (MarkedTowerPhysicalGraftGraphs state node loopless) where
  forward := markedTowerPhysicalGraftAssemble state node loopless
  backward := markedTowerPhysicalGraftExtract state node loopless
  left_inverse := marked_tower_graft_ENTIRE_assemble_extract state node loopless
  right_inverse := marked_tower_graft_ENTIRE_extract_assemble state node loopless

 theorem marked_tower_graft_ENTIRE_loopless
    (originalLoopless : Loopless state.relation)
    (graph : MarkedTowerPhysicalGraftChoices state node loopless) :
    Loopless (markedTowerPhysicalGraftRelation state node loopless graph) := by
  intro a edge
  by_cases member : node.region a
  · change (if ha : node.region a then
      if hb : node.region a then graph.val.val (some ⟨a,ha⟩) (some ⟨a,hb⟩)
      else state.relation a a else state.relation a a) at edge
    simp only [dite_eq_left member] at edge
    exact graph.val.property.1 (some ⟨a,member⟩) edge
  · exact originalLoopless a ((marked_tower_graft_ENTIRE_exterior_arcs state node loopless graph a a (Or.inl member)).mp edge)


 theorem marked_tower_graft_ENTIRE_independent_body_strong
    (graph : MarkedTowerPhysicalGraftChoices state node loopless) :
    Strong (fun a b : {v // node.region v} => graph.val.val (some a) (some b)) := by
  let parent := node.returnState state
  let owner := markedLevelLabel parent
  let C := fun q => q≠owner none
  have old : ∀ a : {v // node.region v}, C (owner (some a)) := by
    intro a same
    have impossible := (original_tower_return_fresh_fiber state node (some a)).mp same
    cases impossible
  intro a b
  have original := (reach_induced_iff a b).mpr
    (original_tower_node_strong state node a.val b.val a.property b.property)
  have projected : Reach (inside (quotientRelation graph.val.val owner) C)
      (owner (some a)) (owner (some b)) := by
    apply reach_map_skipping (fun a : {v // node.region v} => owner (some a)) ?_ original
    intro x y edge
    by_cases same : owner (some x)=owner (some y)
    · exact Or.inl same
    · refine Or.inr ⟨old x,old y,?_⟩
      rw [graph.val.property.2.2.2.2]
      exact ⟨same,some x,some y,rfl,rfl,edge⟩
  have lifted := quotient_reach_lift_inside graph.val.property.2.1 (old a) projected
  apply (option_sink_reach_iff (F := inside graph.val.val (fun v => C (owner v)))
    (fun q edge => edge.1 rfl)
    (fun x y => and_iff_right (old x) |>.trans (and_iff_right (old y))) a b).mp
  exact lifted

 theorem marked_tower_graft_ENTIRE_original_physical_strong
    (graph : MarkedTowerPhysicalGraftChoices state node loopless) :
    Strong (markedTowerPhysicalGraftRelation state node loopless graph) := by
  have body := marked_tower_graft_ENTIRE_independent_body_strong state node loopless graph
  intro a b
  apply reach_lift id ?_ (state.strong a b)
  intro x y edge
  by_cases hx : node.region x
  · by_cases hy : node.region y
    · exact reach_map (fun z : {v // node.region v} => z.val)
        (fun p q hit => by
          change markedTowerPhysicalGraftRelation state node loopless graph p.val q.val
          simpa only [markedTowerPhysicalGraftRelation,dite_eq_left p.property,dite_eq_left q.property] using hit)
        (body ⟨x,hx⟩ ⟨y,hy⟩)
    · exact .tail .refl ((marked_tower_graft_ENTIRE_exterior_arcs state node loopless graph x y (Or.inr hy)).mpr edge)
  · exact .tail .refl ((marked_tower_graft_ENTIRE_exterior_arcs state node loopless graph x y (Or.inl hx)).mpr edge)

noncomputable def markedTowerPhysicalGraftReturnedBody
    (graph : MarkedTowerPhysicalGraftChoices state node loopless) :
    SelfcoreTowerReturnGraph {v // node.region v} node.entry where
  graph := ⟨graph.val.val,marked_tower_varying_graph_strong (node.returnState state) graph.val,
    graph.val.property.1,marked_tower_varying_graph_header_valid (node.returnState state) graph.val⟩
  bodyStrong := marked_tower_graft_ENTIRE_independent_body_strong state node loopless graph
  returnRow a := marked_tower_graft_ENTIRE_fresh_source_row state node loopless graph (some a)

 theorem marked_tower_graft_ENTIRE_body_hierarchy
    (graph : MarkedTowerPhysicalGraftChoices state node loopless) :
    HUreducible (inside (markedTowerPhysicalGraftRelation state node loopless graph) node.region) node.entry.val := by
  apply hu_from_induced node.entry
  have localHu := collapse_hu (selfcoreTowerReturnBodyGraph (subtypeListing state.vertices node.region)
    (markedTowerPhysicalGraftReturnedBody state node loopless graph)).property.2.2
  have same : inducedRelation (markedTowerPhysicalGraftRelation state node loopless graph) node.region=
      (fun a b : {v // node.region v} => graph.val.val (some a) (some b)) := by
    funext a b
    simp only [inducedRelation,markedTowerPhysicalGraftRelation,dite_eq_left a.property,dite_eq_left b.property]
  rw [same]
  exact localHu

 theorem marked_tower_graft_ENTIRE_block_quotient
    (graph : MarkedTowerPhysicalGraftChoices state node loopless) :
    blockRelation (markedTowerPhysicalGraftRelation state node loopless graph) node.region=
      blockRelation state.relation node.region := by
  funext q r
  apply propext
  unfold blockRelation quotientRelation
  apply and_congr_right
  intro different
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  apply and_congr_right
  intro first
  apply and_congr_right
  intro second
  have outside : ¬node.region a ∨ ¬node.region b := by
    by_cases ha : node.region a
    · right
      intro hb
      exact different (first.symm.trans (((block_vertex_none.mpr ha).trans
        (block_vertex_none.mpr hb).symm).trans second))
    · exact Or.inl ha
  exact marked_tower_graft_ENTIRE_exterior_arcs state node loopless graph a b outside

 theorem marked_tower_graft_ENTIRE_original_header_valid
    (graph : MarkedTowerPhysicalGraftChoices state node loopless) :
    T1T2Collapse (markedTowerPhysicalGraftRelation state node loopless graph) state.header := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have entry := entry_from_child (descent_hierarchy hierarchy node.descent)
  have ports : ∀ a b, ¬node.region a → node.region b →
      markedTowerPhysicalGraftRelation state node loopless graph a b → b=node.entry.val := by
    intro a b outside member edge
    exact entry a b outside member ((marked_tower_graft_ENTIRE_exterior_arcs state node loopless graph a b (Or.inl outside)).mp edge)
  apply common_entry_unquotient_reducible state.vertices.elements state.vertices.complete ports node.outsideHeader
    (marked_tower_graft_ENTIRE_original_physical_strong state node loopless graph state.header)
    (marked_tower_graft_ENTIRE_body_hierarchy state node loopless graph)
  rw [marked_tower_graft_ENTIRE_block_quotient state node loopless graph]
  exact strong_block_quotient_reducible state.vertices.elements state.vertices.complete ⟨node.entry.val,node.entry.property⟩
    (original_tower_node_strong state node) (state.strong state.header) state.headerValid

noncomputable def markedTowerPhysicalGraftState
    (graph : MarkedTowerPhysicalGraftChoices state node loopless) : MarkedStrongState.{u} where
  carrier := state.carrier
  vertices := state.vertices
  relation := markedTowerPhysicalGraftRelation state node loopless graph
  header := state.header
  marks := state.marks
  strong := marked_tower_graft_ENTIRE_original_physical_strong state node loopless graph
  headerValid := marked_tower_graft_ENTIRE_original_header_valid state node loopless graph
end PhysicalGraft

/-! Full actual ancestor frame recovery and actual earlier minimum-exit
strata after independent physical grafting. -/
section AncestorGraft
variable (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
variable (loopless : Loopless (node.returnState state).relation)
variable (graph : MarkedTowerPhysicalGraftChoices state node loopless)

theorem marked_tower_graft_ENTIRE_parent_deleted_reach
    (P : state.carrier → Prop) (contains : ∀ v,node.region v → P v)
    (h : state.carrier) (outside : ¬node.region h) (a b : state.carrier) :
    Reach (deleteVertex (inside (markedTowerPhysicalGraftRelation state node loopless graph) P) h) a b ↔
      Reach (deleteVertex (inside state.relation P) h) a b := by
  have freshBody := marked_tower_graft_ENTIRE_independent_body_strong state node loopless graph
  constructor
  · apply reach_lift id
    intro x y edge
    by_cases hx : node.region x
    · by_cases hy : node.region y
      · apply reach_mono _ (original_tower_node_strong state node x y hx hy)
        intro p q hit
        exact ⟨fun same => outside (same ▸ hit.1),fun same => outside (same ▸ hit.2.1),
          contains p hit.1,contains q hit.2.1,hit.2.2⟩
      · exact .tail .refl ⟨edge.1,edge.2.1,edge.2.2.1,edge.2.2.2.1,
          (marked_tower_graft_ENTIRE_exterior_arcs state node loopless graph x y (Or.inr hy)).mp edge.2.2.2.2⟩
    · exact .tail .refl ⟨edge.1,edge.2.1,edge.2.2.1,edge.2.2.2.1,
        (marked_tower_graft_ENTIRE_exterior_arcs state node loopless graph x y (Or.inl hx)).mp edge.2.2.2.2⟩
  · apply reach_lift id
    intro x y edge
    by_cases hx : node.region x
    · by_cases hy : node.region y
      · apply reach_map (fun z : {v // node.region v} => z.val) _ (freshBody ⟨x,hx⟩ ⟨y,hy⟩)
        intro p q hit
        refine ⟨fun same => outside (same ▸ p.property),fun same => outside (same ▸ q.property),
          contains p.val p.property,contains q.val q.property,?_⟩
        simpa only [markedTowerPhysicalGraftRelation,dite_eq_left p.property,dite_eq_left q.property] using hit
      · exact .tail .refl ⟨edge.1,edge.2.1,edge.2.2.1,edge.2.2.2.1,
          (marked_tower_graft_ENTIRE_exterior_arcs state node loopless graph x y (Or.inr hy)).mpr edge.2.2.2.2⟩
    · exact .tail .refl ⟨edge.1,edge.2.1,edge.2.2.1,edge.2.2.2.1,
        (marked_tower_graft_ENTIRE_exterior_arcs state node loopless graph x y (Or.inl hx)).mpr edge.2.2.2.2⟩

theorem marked_tower_graft_ENTIRE_parent_child_region
    (P : state.carrier → Prop) (contains : ∀ v,node.region v → P v)
    (h : state.carrier) (outside : ¬node.region h) (t : state.carrier) :
    ChildRegion (markedTowerPhysicalGraftRelation state node loopless graph) P h t=
      ChildRegion state.relation P h t := by
  funext v
  unfold ChildRegion DeletedSCC SameSCC
  apply propext
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr
    (marked_tower_graft_ENTIRE_parent_deleted_reach state node loopless graph P contains h outside t v)
    (marked_tower_graft_ENTIRE_parent_deleted_reach state node loopless graph P contains h outside v t)))

theorem marked_tower_graft_ENTIRE_current_child_region
    (t : {v // node.region v}) :
    ChildRegion (markedTowerPhysicalGraftRelation state node loopless graph) node.region node.entry.val t.val=
      ChildRegion state.relation node.region node.entry.val t.val := by
  let fresh := markedTowerPhysicalGraftReturnedBody state node loopless graph
  let original : SelfcoreTowerReturnGraph {v // node.region v} node.entry := {
    graph := ⟨(node.returnState state).relation,(node.returnState state).strong,loopless,(node.returnState state).headerValid⟩
    bodyStrong := fun a b => (reach_induced_iff a b).mpr
      (original_tower_node_strong state node a.val b.val a.property b.property)
    returnRow := fun _ => Iff.rfl }
  have scc := marked_tower_varying_ENTIRE_actual_SCCs_recovered (node.returnState state) graph.val (some t)
  have bodies : ChildRegion (fun a b : {v // node.region v} => graph.val.val (some a) (some b))
      (fun _ => True) node.entry t =
    ChildRegion (inducedRelation state.relation node.region) (fun _ => True) node.entry t := by
    funext a
    have hscc := Iff.of_eq (congrFun scc (some a))
    have new := congrFun (selfcore_return_body_first_child_exact node.entry fresh t) (some a)
    have old := congrFun (selfcore_return_body_first_child_exact node.entry original t) (some a)
    change ChildRegion graph.val.val (fun _ => True) (some node.entry) (some t) (some a)=_ at new
    change ChildRegion (node.returnState state).relation (fun _ => True) (some node.entry) (some t) (some a)=_ at old
    have whole : ChildRegion graph.val.val (fun _ => True) (some node.entry) (some t) (some a) ↔
      ChildRegion (node.returnState state).relation (fun _ => True) (some node.entry) (some t) (some a) := by
      unfold ChildRegion
      simp only [inside_true_eq,true_and]
      exact hscc
    exact propext ((Iff.of_eq new).symm.trans (whole.trans (Iff.of_eq old)))
  have induce : ∀ E : state.carrier → state.carrier → Prop, ∀ a : {v // node.region v},
      ChildRegion (inducedRelation E node.region) (fun _ => True) node.entry t a ↔
      ChildRegion E node.region node.entry.val t.val a.val := by
    intro E a
    unfold ChildRegion DeletedSCC SameSCC
    simp only [inside_true_eq,true_and]
    have ne : a≠node.entry ↔ a.val≠node.entry.val :=
      ⟨fun h eq => h (Subtype.ext eq),fun h eq => h (congrArg Subtype.val eq)⟩
    exact ((and_congr ne (and_congr (deleted_reach_induced_iff node.entry t a)
      (deleted_reach_induced_iff node.entry a t))).trans (and_iff_right a.property).symm)
  have insideBody : inducedRelation (markedTowerPhysicalGraftRelation state node loopless graph) node.region=
      (fun a b : {v // node.region v} => graph.val.val (some a) (some b)) := by
    funext a b
    simp only [inducedRelation,markedTowerPhysicalGraftRelation,dite_eq_left a.property,dite_eq_left b.property]
  funext a
  apply propext
  by_cases member : node.region a
  · let b : {v // node.region v} := ⟨a,member⟩
    have moved := Iff.of_eq (congrFun bodies b)
    rw [←insideBody] at moved
    exact (induce _ b).symm.trans (moved.trans (induce _ b))
  · exact ⟨fun h => False.elim (member h.1),fun h => False.elim (member h.1)⟩
end AncestorGraft
section OriginalAncestorGraft
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (loopless : Loopless (OriginalTowerReturnNode.returnState state
  (markedTowerOriginalAncestorNode state d ancestor positive)).relation)
variable (graph : MarkedTowerPhysicalGraftChoices state
  (markedTowerOriginalAncestorNode state d ancestor positive) loopless)

 theorem marked_tower_graft_ALL_original_ancestor_child_regions
    (i : Nat) (bounded : i<d+1) :
    ChildRegion (markedTowerPhysicalGraftRelation state (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph)
      (ancestor.region i) (ancestor.header i) (ancestor.representative i)=ancestor.region (i+1) := by
  by_cases last : i=d
  · subst i
    exact (marked_tower_graft_ENTIRE_current_child_region state
      (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph
      ⟨ancestor.representative d,(ancestor.proper d (by omega)).1⟩).trans
      (ancestor.nextRegion d (by omega)).symm
  · have earlier : i<d := by omega
    have outside : ¬ancestor.region d (ancestor.header i) := by
      intro member
      have inner := tower_ancestor_frame_nested state ancestor (i+1) d (by omega) (by omega)
        (ancestor.header i) member
      rw [ancestor.nextRegion i bounded] at inner
      exact inner.2.1 rfl
    exact (marked_tower_graft_ENTIRE_parent_child_region state
      (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph (ancestor.region i)
      (fun v member => tower_ancestor_frame_nested state ancestor i d (by omega) (by omega) v member)
      (ancestor.header i) outside (ancestor.representative i)).trans (ancestor.nextRegion i bounded).symm

 theorem marked_tower_graft_current_original_child_entry
    (a b : state.carrier) (outside : ¬ancestor.region (d+1) a)
    (member : ancestor.region (d+1) b)
    (edge : markedTowerPhysicalGraftRelation state (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph a b) :
    b=ancestor.header (d+1) := by
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let parent := node.returnState state
  let q := markedTowerAncestorCanonicalChild state d ancestor positive
  have oldPorts := entry_from_child (ancestor.nextHierarchy d (by omega))
  rw [←ancestor.nextRegion d (by omega)] at oldPorts
  by_cases ha : ancestor.region d a
  · have hb := tower_ancestor_frame_nested state ancestor d (d+1) (by omega) (by omega) b member
    let aa : {v // node.region v} := ⟨a,ha⟩
    let bb : {v // node.region v} := ⟨b,hb⟩
    have bOwner : markedLevelLabel parent (some bb)=q :=
      (marked_tower_ancestor_ENTIRE_canonical_child_fiber state d ancestor positive (some bb)).mp member
    have aOwner : markedLevelLabel parent (some aa)≠q := by
      intro hit
      exact outside ((marked_tower_ancestor_ENTIRE_canonical_child_fiber state d ancestor positive (some aa)).mpr hit)
    have moved : graph.val.val (some aa) (some bb) := by
      change (if ha : ancestor.region d a then
        if hb : ancestor.region d b then graph.val.val (some ⟨a,ha⟩) (some ⟨b,hb⟩)
        else state.relation a b else state.relation a b) at edge
      simpa only [dite_eq_left ha,dite_eq_left hb] using edge
    have destination := graph.val.property.2.2.2.1 (some aa) (some bb) moved
      (fun same => aOwner (same.trans bOwner))
    have oldCellPorts : ∀ x y : parent.carrier, ¬(markedLevelLabel parent x=q) →
        markedLevelLabel parent y=q → parent.relation x y → y=some ⟨ancestor.header (d+1),
          tower_ancestor_frame_nested state ancestor d (d+1) (by omega) (by omega) _
            (by rw [ancestor.nextRegion d (by omega)]; exact ancestor.nextEntry d (by omega))⟩ := by
      intro x y xOut yIn hit
      cases y with
      | none => exact False.elim ((marked_tower_ancestor_ENTIRE_canonical_child_fiber state d ancestor positive none).mpr yIn)
      | some y =>
        have yMember := (marked_tower_ancestor_ENTIRE_canonical_child_fiber state d ancestor positive (some y)).mpr yIn
        cases x with
        | none =>
          have same : y=node.entry := hit
          have excluded : ¬ancestor.region (d+1) node.entry.val := by
            rw [ancestor.nextRegion d (by omega)]
            exact fun h => h.2.1 rfl
          exact False.elim (excluded (same ▸ yMember))
        | some x =>
          have xOutside : ¬ancestor.region (d+1) x.val := fun h => xOut
            ((marked_tower_ancestor_ENTIRE_canonical_child_fiber state d ancestor positive (some x)).mp h)
          exact congrArg some (Subtype.ext (oldPorts x.val y.val xOutside yMember hit))
    have canonical : ∀ x y : parent.carrier, ¬(markedLevelLabel parent x=q) →
        markedLevelLabel parent y=q → parent.relation x y → y=markedLevelEntry parent q := by
      intro x y xOut yIn hit
      simpa only [yIn] using (markedTowerLevelGraph parent loopless).property.2.2.2.1 x y hit
        (fun same => xOut (same.trans yIn))
    have rootOut : ¬markedLevelLabel parent parent.header=q := by
      intro hit
      have child := (marked_tower_ancestor_ENTIRE_canonical_child_fiber state d ancestor positive parent.header).mpr hit
      change ancestor.region (d+1) (ancestor.header d) at child
      rw [ancestor.nextRegion d (by omega)] at child
      exact child.2.1 rfl
    have entryIn := (marked_level_entry_spec parent q).1
    have entryEq := common_entry_unique (S := fun v : parent.carrier => markedLevelLabel parent v=q)
      (root := parent.header) rootOut entryIn (parent.strong parent.header (markedLevelEntry parent q))
      canonical oldCellPorts
    rw [bOwner,entryEq] at destination
    exact congrArg Subtype.val (Option.some.inj destination)
  · exact oldPorts a b outside member
      ((marked_tower_graft_ENTIRE_exterior_arcs state (markedTowerOriginalAncestorNode state d ancestor positive)
        loopless graph a b (Or.inl ha)).mp edge)

 theorem marked_tower_graft_ALL_original_ancestor_hierarchies
    (i : Nat) (bounded : i<d+1) :
    EntryHierarchy (markedTowerPhysicalGraftRelation state (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph)
      (ancestor.region (i+1)) (ancestor.header (i+1)) := by
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let E := markedTowerPhysicalGraftRelation state node loopless graph
  have regions := marked_tower_graft_ALL_original_ancestor_child_regions state d ancestor positive loopless graph i bounded
  have member : ancestor.region (i+1) (ancestor.header (i+1)) := by
    rw [ancestor.nextRegion i bounded]
    exact ancestor.nextEntry i bounded
  have ports : ∀ a b, ¬ancestor.region (i+1) a → ancestor.region (i+1) b → E a b → b=ancestor.header (i+1) := by
    intro a b outside inside hit
    by_cases last : i=d
    · subst i
      exact marked_tower_graft_current_original_child_entry state d ancestor positive loopless graph a b outside inside hit
    · have old := entry_from_child (ancestor.nextHierarchy i bounded)
      rw [←ancestor.nextRegion i bounded] at old
      have exterior : ¬ancestor.region d a := fun h => outside
        (tower_ancestor_frame_nested state ancestor (i+1) d (by omega) (by omega) a h)
      exact old a b outside inside ((marked_tower_graft_ENTIRE_exterior_arcs state node loopless graph a b (Or.inl exterior)).mp hit)
  have outsideRoot : ¬ancestor.region (i+1) state.header := by
    intro inside
    have first := tower_ancestor_frame_nested state ancestor 1 (i+1) (by omega) (by omega) state.header inside
    rw [ancestor.nextRegion 0 (by omega)] at first
    exact first.2.1 ancestor.initialHeader.symm
  have strong := marked_tower_graft_ENTIRE_original_physical_strong state node loopless graph
  have localHU := hu_region_restriction (collapse_hu (marked_tower_graft_ENTIRE_original_header_valid state node loopless graph))
    ports outsideRoot (strong state.header (ancestor.header (i+1)))
  apply hu_has_hierarchy_bounded state.vertices.elements state.vertices.complete
    state.vertices.elements.length state.vertices.elements (ancestor.region (i+1)) (ancestor.header (i+1))
    (by omega) (fun v _ => state.vertices.complete v) member ports _ localHU
  intro v inside
  rw [←regions]
  apply child_region_strong (E := E) (S := ancestor.region i) (root := ancestor.header i) (t := ancestor.representative i)
  · exact (Iff.of_eq (congrFun regions _)).mpr member
  · exact (Iff.of_eq (congrFun regions _)).mpr inside

noncomputable def markedTowerPhysicalGraftAncestorFrame :
    TowerPhysicalAncestorFrame (markedTowerPhysicalGraftState state
      (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph) (d+1) where
  region := ancestor.region
  header := ancestor.header
  representative := ancestor.representative
  initial := ancestor.initial
  initialHeader := ancestor.initialHeader
  proper := ancestor.proper
  nextRegion i bounded := (marked_tower_graft_ALL_original_ancestor_child_regions state d ancestor positive loopless graph i bounded).symm
  nextEntry i bounded := by
    change ChildRegion (markedTowerPhysicalGraftRelation state (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph) _ _ _ _
    rw [marked_tower_graft_ALL_original_ancestor_child_regions state d ancestor positive loopless graph i bounded]
    rw [ancestor.nextRegion i bounded]
    exact ancestor.nextEntry i bounded
  nextHierarchy i bounded := by
    change EntryHierarchy (markedTowerPhysicalGraftRelation state (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph)
      (ChildRegion (markedTowerPhysicalGraftRelation state (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph)
        (ancestor.region i) (ancestor.header i) (ancestor.representative i)) (ancestor.header (i+1))
    rw [marked_tower_graft_ALL_original_ancestor_child_regions state d ancestor positive loopless graph i bounded]
    exact marked_tower_graft_ALL_original_ancestor_hierarchies state d ancestor positive loopless graph i bounded

 theorem marked_tower_graft_ALL_actual_earlier_layer_hits
    (a : state.carrier) (i : Fin d) :
    towerPhysicalLayerHit (markedTowerPhysicalGraftState state (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph)
      (markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph) a i.castSucc=
      towerPhysicalLayerHit state ancestor a i.castSucc := by
  unfold towerPhysicalLayerHit
  apply congrArg (fun P : Prop => decide P)
  apply propext
  change (∃ b,TowerPhysicalAncestorLayer state ancestor i.castSucc b ∧
    markedTowerPhysicalGraftRelation state (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph a b) ↔ _
  apply exists_congr
  intro b
  apply and_congr_right
  intro layer
  have exterior : ¬ancestor.region d b := fun member => layer.2
    (tower_ancestor_frame_nested state ancestor (i.val+1) d (by have bound := i.isLt; omega) (by omega) b member)
  exact marked_tower_graft_ENTIRE_exterior_arcs state (markedTowerOriginalAncestorNode state d ancestor positive)
    loopless graph a b (Or.inr exterior)

 theorem first_exit_layer_some_of_first_hit (depth : Nat) (hit : Fin depth → Bool) (i : Fin depth)
    (present : hit i=true) (earlier : ∀ j,j.val<i.val → hit j=false) :
    firstExitLayer depth hit=some i := by
  cases found : firstExitLayer depth hit with
  | none =>
    have absent := (first_exit_layer_none depth hit).mp found i
    rw [present] at absent
    cases absent
  | some m =>
    obtain ⟨seen,before⟩ := first_exit_layer_some depth hit m found
    have notLess : ¬m.val<i.val := by
      intro less
      have absent := earlier m less
      rw [seen] at absent
      cases absent
    have notGreater : ¬i.val<m.val := by
      intro less
      have absent := before i less
      rw [present] at absent
      cases absent
    have same : m=i := Fin.ext (by omega)
    exact congrArg some same

 theorem marked_tower_graft_ALL_actual_earlier_minimum_exits
    (a : state.carrier) (i : Fin d) :
    towerPhysicalMinimumExit (markedTowerPhysicalGraftState state (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph)
      (markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph) a=some i.castSucc ↔
      towerPhysicalMinimumExit state ancestor a=some i.castSucc := by
  let assembled := markedTowerPhysicalGraftState state (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph
  let frame := markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph
  have moved := marked_tower_graft_ALL_actual_earlier_layer_hits state d ancestor positive loopless graph a
  have route : ∀ j : Fin (d+1),j.val<i.val → ∃ k : Fin d,k.castSucc=j := by
    intro j before
    exact ⟨⟨j.val,by have bounded := i.isLt; omega⟩,Fin.ext rfl⟩
  constructor
  · intro found
    obtain ⟨present,earlier⟩ := first_exit_layer_some (d+1) (towerPhysicalLayerHit assembled frame a) i.castSucc found
    apply first_exit_layer_some_of_first_hit (d+1) (towerPhysicalLayerHit state ancestor a) i.castSucc
    · exact (moved i) ▸ present
    · intro j before
      obtain ⟨k,rfl⟩ := route j before
      exact (moved k) ▸ earlier k.castSucc before
  · intro found
    obtain ⟨present,earlier⟩ := first_exit_layer_some (d+1) (towerPhysicalLayerHit state ancestor a) i.castSucc found
    apply first_exit_layer_some_of_first_hit (d+1) (towerPhysicalLayerHit assembled frame a) i.castSucc
    · exact (moved i).symm ▸ present
    · intro j before
      obtain ⟨k,rfl⟩ := route j before
      exact (moved k).symm ▸ earlier k.castSucc before

 theorem marked_tower_graft_ALL_actual_earlier_histogram_counts
    (i : Fin d) :
    towerAncestorHistogram (markedTowerPhysicalGraftState state (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph) d
      (markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph) i.castSucc=
      towerAncestorHistogram state d ancestor i.castSucc := by
  unfold towerAncestorHistogram
  change selectionSize (towerAncestorPhysicalChildren state d ancestor).elements
    (fun a => towerPhysicalMinimumExit (markedTowerPhysicalGraftState state (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph)
      (markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph) a.val=some i.castSucc)=_
  apply congrArg (selectionSize (towerAncestorPhysicalChildren state d ancestor).elements)
  funext a
  exact propext (marked_tower_graft_ALL_actual_earlier_minimum_exits state d ancestor positive loopless graph a.val i)
end OriginalAncestorGraft

/-! Both independent cell/graft inverse maps joined to the entire actual
minimum-exit histogram, including the varying last mandatory component. -/
section
variable (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
variable (loopless : Loopless (node.returnState state).relation)
variable (graph : MarkedTowerPhysicalGraftChoices state node loopless)
noncomputable def markedTowerPhysicalGraftIndependentCells :=
  (markedTowerOriginalAboveIndependentCellsLabels (node.returnState state) loopless
    (some (markedLevelLabel (node.returnState state) none)) none
    (by change none ≠ some _; simp)).forward graph

theorem marked_tower_graft_ALL_independent_returned_child_graphs
    (q : MarkedLevelVertex (node.returnState state)) :
    returnRelation graph.val.val (fun a => markedLevelLabel (node.returnState state) a=q)
      ⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec _ _).1⟩ =
      ((markedTowerPhysicalGraftIndependentCells state node loopless graph q).fst.val).graph.val := by
  let choices := (markedTowerOriginalAboveChoicesLabels (node.returnState state) loopless
    (some (markedLevelLabel (node.returnState state) none)) none
    (by change none ≠ some _; simp)).forward graph
  have inverse := congrArg (fun g : MarkedTowerVaryingFixedAboveGraphs (node.returnState state) loopless
    (some (markedLevelLabel (node.returnState state) none)) => g.val)
    ((markedTowerOriginalAboveChoicesLabels (node.returnState state) loopless
      (some (markedLevelLabel (node.returnState state) none)) none
      (by change none ≠ some _; simp)).left_inverse graph)
  change markedTowerVaryingChoicesToGraph (node.returnState state) choices.val=graph.val at inverse
  have recovered := marked_tower_varying_assembled_ALL_return_graphs_exact (node.returnState state) choices.val q
  rw [inverse] at recovered
  exact recovered
noncomputable def markedTowerIndependentCellsPhysicalGraftChoice
    (cells : MarkedTowerIndependentAboveCellChoices (node.returnState state) loopless
      (some (markedLevelLabel (node.returnState state) none))) :
    MarkedTowerPhysicalGraftChoices state node loopless :=
  (markedTowerOriginalAboveIndependentCellsLabels (node.returnState state) loopless
    (some (markedLevelLabel (node.returnState state) none)) none
    (by change none ≠ some _; simp)).backward cells

theorem marked_tower_graft_ENTIRE_independent_cells_assembly_extraction
    (cells : MarkedTowerIndependentAboveCellChoices (node.returnState state) loopless
      (some (markedLevelLabel (node.returnState state) none))) :
    markedTowerPhysicalGraftIndependentCells state node loopless
      (markedTowerIndependentCellsPhysicalGraftChoice state node loopless cells)=cells :=
  (markedTowerOriginalAboveIndependentCellsLabels (node.returnState state) loopless
    (some (markedLevelLabel (node.returnState state) none)) none
    (by change none ≠ some _; simp)).right_inverse cells

theorem marked_tower_graft_ENTIRE_independent_cells_extraction_assembly :
    markedTowerIndependentCellsPhysicalGraftChoice state node loopless
      (markedTowerPhysicalGraftIndependentCells state node loopless graph)=graph :=
  (markedTowerOriginalAboveIndependentCellsLabels (node.returnState state) loopless
    (some (markedLevelLabel (node.returnState state) none)) none
    (by change none ≠ some _; simp)).left_inverse graph

end
section
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (loopless : Loopless (OriginalTowerReturnNode.returnState state
  (markedTowerOriginalAncestorNode state d ancestor positive)).relation)
variable (graph : MarkedTowerPhysicalGraftChoices state
  (markedTowerOriginalAncestorNode state d ancestor positive) loopless)

theorem marked_tower_graft_ALL_actual_last_minimum_shooters
    (a : {v // ancestor.region (d+1) v}) :
    towerPhysicalMinimumExit (markedTowerPhysicalGraftState state
      (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph)
      (markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph) a.val=some ⟨d,by omega⟩ ↔
    (((markedTowerPhysicalGraftIndependentCells state
      (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph
      (markedTowerAncestorCanonicalChild state d ancestor positive)).fst.val).graph.val
        (some ((markedTowerAncestorPhysicalChildLabels state d ancestor positive).forward a)) none ∧
      ¬MarkedTowerAboveExit (OriginalTowerReturnNode.returnState state
        (markedTowerOriginalAncestorNode state d ancestor positive)) loopless
        (some (markedLevelLabel (OriginalTowerReturnNode.returnState state
          (markedTowerOriginalAncestorNode state d ancestor positive)) none))
        ((markedTowerAncestorPhysicalChildLabels state d ancestor positive).forward a).val) := by
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let parent := node.returnState state
  let assembled := markedTowerPhysicalGraftState state node loopless graph
  let frame := markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph
  let labels := markedTowerAncestorPhysicalChildLabels state d ancestor positive
  let q := markedTowerAncestorCanonicalChild state d ancestor positive
  have mandatory := tower_ancestor_return_mandatory assembled d frame node.entry
    (towerAncestorParentSource state d ancestor a)
  change towerPhysicalMinimumExit assembled frame a.val=some ⟨d,by omega⟩ ↔
    (∃ target,¬towerAncestorReturnChild assembled d frame target ∧
      returnRelation assembled.relation (ancestor.region d) node.entry (labels.forward a).val target) ∧
    ¬returnRelation assembled.relation (ancestor.region d) node.entry (labels.forward a).val none at mandatory
  have recovered := marked_tower_graft_ENTIRE_return_graph state node loopless graph
  change returnRelation assembled.relation (ancestor.region d) node.entry=graph.val.val at recovered
  rw [recovered] at mandatory
  have child := marked_tower_graft_ALL_independent_returned_child_graphs state node loopless graph q
  have fresh := congrFun (congrFun child (some (labels.forward a))) none
  change (∃ b,¬markedLevelLabel parent b=q ∧ graph.val.val (labels.forward a).val b)=_ at fresh
  have exterior : (∃ b,¬towerAncestorReturnChild assembled d frame b ∧ graph.val.val (labels.forward a).val b) ↔
      ∃ b,¬markedLevelLabel parent b=q ∧ graph.val.val (labels.forward a).val b := by
    apply exists_congr
    intro b
    apply and_congr_left
    intro _
    have same : towerAncestorReturnChild assembled d frame b ↔ towerAncestorReturnChild state d ancestor b := by
      cases b with
      | none => exact Iff.rfl
      | some b => exact Iff.rfl
    exact not_congr (same.trans (marked_tower_ancestor_ENTIRE_canonical_child_fiber state d ancestor positive b))
  have above := marked_tower_original_node_ENTIRE_above_exit_fresh_edge state node loopless (labels.forward a).val
  have fixed := marked_tower_graft_ENTIRE_fresh_target_column state node loopless graph (labels.forward a).val
  exact mandatory.trans (and_congr (exterior.trans (Iff.of_eq fresh)) (not_congr (fixed.trans above.symm)))

theorem marked_tower_graft_ALL_actual_last_histogram_count :
    towerAncestorHistogram (markedTowerPhysicalGraftState state
      (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph) d
      (markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph) ⟨d,by omega⟩ =
    markedTowerAboveChildMandatorySize (OriginalTowerReturnNode.returnState state
      (markedTowerOriginalAncestorNode state d ancestor positive)) loopless
      (some (markedLevelLabel (OriginalTowerReturnNode.returnState state
        (markedTowerOriginalAncestorNode state d ancestor positive)) none))
      (markedTowerAncestorCanonicalChild state d ancestor positive)
      ((markedTowerPhysicalGraftIndependentCells state
        (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph
        (markedTowerAncestorCanonicalChild state d ancestor positive)).fst.val) := by
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let parent := node.returnState state
  let assembled := markedTowerPhysicalGraftState state node loopless graph
  let frame := markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph
  let labels := markedTowerAncestorPhysicalChildLabels state d ancestor positive
  let q := markedTowerAncestorCanonicalChild state d ancestor positive
  let child := (markedTowerPhysicalGraftIndependentCells state node loopless graph q).fst.val
  let above := fun a : MarkedTowerAncestorIndependentCell state d ancestor positive =>
    MarkedTowerAboveExit parent loopless (some (markedLevelLabel parent none)) a.val
  let found := fun a : {v // ancestor.region (d+1) v} =>
    towerPhysicalMinimumExit assembled frame a.val=some ⟨d,by omega⟩
  let cellListing := subtypeListing parent.vertices (fun a => markedLevelLabel parent a=q)
  let shooters := subtypeListing cellListing (fun a => child.graph.val (some a) none)
  let source := subtypeListing (towerAncestorPhysicalChildren state d ancestor) found
  let target := subtypeListing shooters (fun a => ¬above a.val)
  have law := marked_tower_graft_ALL_actual_last_minimum_shooters state d ancestor positive loopless graph
  let correspondence : LabelIso {a // found a}
      {a : {a : MarkedTowerAncestorIndependentCell state d ancestor positive // child.graph.val (some a) none} // ¬above a.val} := {
    forward := fun a => ⟨⟨labels.forward a.val,(law a.val).mp a.property |>.1⟩,(law a.val).mp a.property |>.2⟩
    backward := fun a => ⟨labels.backward a.val.val,by
      apply (law (labels.backward a.val.val)).mpr
      change child.graph.val (some (labels.forward (labels.backward a.val.val))) none ∧
        ¬above (labels.forward (labels.backward a.val.val))
      rw [labels.right_inverse]
      exact ⟨a.val.property,a.property⟩⟩
    left_inverse := fun a => Subtype.ext (labels.left_inverse a.val)
    right_inverse := fun a => Subtype.ext (Subtype.ext (labels.right_inverse a.val.val)) }
  change selectionSize (towerAncestorPhysicalChildren state d ancestor).elements found=target.elements.length
  rw [←selection_size_listing]
  exact bijection_listing_length source target correspondence.forward correspondence.backward
    correspondence.left_inverse correspondence.right_inverse

theorem marked_tower_graft_ALL_actual_FULL_histogram :
    towerAncestorHistogram (markedTowerPhysicalGraftState state
      (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph) d
      (markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph) =
    markedTowerAncestorIndependentChildSignature state d ancestor positive loopless
      ((markedTowerPhysicalGraftIndependentCells state
        (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph
        (markedTowerAncestorCanonicalChild state d ancestor positive)).fst.val) := by
  funext i
  rw [marked_tower_ancestor_ENTIRE_independent_child_FULL_signature state d ancestor positive loopless
    _ (markedTowerPhysicalGraftIndependentCells state
      (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph
      (markedTowerAncestorCanonicalChild state d ancestor positive)).fst.property i]
  by_cases before : i.val<d
  · rw [dite_eq_left before]
    have same : i=(⟨i.val,before⟩ : Fin d).castSucc := Fin.ext rfl
    exact (congrArg (towerAncestorHistogram (markedTowerPhysicalGraftState state
      (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph) d
      (markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph)) same).trans
      (marked_tower_graft_ALL_actual_earlier_histogram_counts state d ancestor positive loopless graph ⟨i.val,before⟩)
  · rw [dite_eq_right before]
    have same : i=⟨d,by omega⟩ := Fin.ext (by change i.val=d; have bound := i.isLt; omega)
    rw [same]
    exact marked_tower_graft_ALL_actual_last_histogram_count state d ancestor positive loopless graph
variable (cells : MarkedTowerIndependentAboveCellChoices
  (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless
  (some (markedLevelLabel (OriginalTowerReturnNode.returnState state
    (markedTowerOriginalAncestorNode state d ancestor positive)) none)))

theorem marked_tower_independent_graft_ALL_actual_FULL_histogram :
    towerAncestorHistogram (markedTowerPhysicalGraftState state
      (markedTowerOriginalAncestorNode state d ancestor positive) loopless
      (markedTowerIndependentCellsPhysicalGraftChoice state
        (markedTowerOriginalAncestorNode state d ancestor positive) loopless cells)) d
      (markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless
        (markedTowerIndependentCellsPhysicalGraftChoice state
          (markedTowerOriginalAncestorNode state d ancestor positive) loopless cells)) =
    markedTowerAncestorIndependentChildSignature state d ancestor positive loopless
      (cells (markedTowerAncestorCanonicalChild state d ancestor positive)).fst.val := by
  have full := marked_tower_graft_ALL_actual_FULL_histogram state d ancestor positive loopless
    (markedTowerIndependentCellsPhysicalGraftChoice state
      (markedTowerOriginalAncestorNode state d ancestor positive) loopless cells)
  rw [marked_tower_graft_ENTIRE_independent_cells_assembly_extraction] at full
  exact full

theorem marked_tower_independent_graft_ENTIRE_actual_signature_fiber_iff (mandatory : Nat) :
    towerAncestorHistogram (markedTowerPhysicalGraftState state
      (markedTowerOriginalAncestorNode state d ancestor positive) loopless
      (markedTowerIndependentCellsPhysicalGraftChoice state
        (markedTowerOriginalAncestorNode state d ancestor positive) loopless cells)) d
      (markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless
        (markedTowerIndependentCellsPhysicalGraftChoice state
          (markedTowerOriginalAncestorNode state d ancestor positive) loopless cells)) =
      markedTowerAncestorInheritedSignatureKey state d ancestor mandatory ↔
    markedTowerAboveChildMandatorySize (OriginalTowerReturnNode.returnState state
      (markedTowerOriginalAncestorNode state d ancestor positive)) loopless
      (some (markedLevelLabel (OriginalTowerReturnNode.returnState state
        (markedTowerOriginalAncestorNode state d ancestor positive)) none))
      (markedTowerAncestorCanonicalChild state d ancestor positive)
      (cells (markedTowerAncestorCanonicalChild state d ancestor positive)).fst.val=mandatory := by
  rw [marked_tower_independent_graft_ALL_actual_FULL_histogram]
  exact marked_tower_ancestor_ENTIRE_independent_child_signature_fiber_iff state d ancestor positive loopless
    _ (cells (markedTowerAncestorCanonicalChild state d ancestor positive)).fst.property mandatory

end

/-! All original physical marks remain valid under independently accepted
return grafts; every exterior/entry root validity is preserved in both ways.
Recursive whole-core shape is still a separate obligation. -/
section
variable (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
variable (loopless : Loopless (node.returnState state).relation)
variable (graph : MarkedTowerPhysicalGraftChoices state node loopless)

theorem marked_tower_graft_ENTIRE_original_common_entry :
    ∀ a b,¬node.region a → node.region b →
      markedTowerPhysicalGraftRelation state node loopless graph a b → b=node.entry.val := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have ports := entry_from_child (descent_hierarchy hierarchy node.descent)
  intro a b outside inside edge
  exact ports a b outside inside
    ((marked_tower_graft_ENTIRE_exterior_arcs state node loopless graph a b (Or.inl outside)).mp edge)

theorem marked_tower_graft_ENTIRE_original_physical_body_strong :
    ∀ a b,node.region a → node.region b →
      Reach (inside (markedTowerPhysicalGraftRelation state node loopless graph) node.region) a b := by
  intro a b ha hb
  exact reach_map (fun z : {v // node.region v} => z.val)
    (fun p q edge => ⟨p.property,q.property,by
      simpa only [markedTowerPhysicalGraftRelation,dite_eq_left p.property,dite_eq_left q.property] using edge⟩)
    (marked_tower_graft_ENTIRE_independent_body_strong state node loopless graph ⟨a,ha⟩ ⟨b,hb⟩)

theorem marked_tower_graft_ENTIRE_EACH_exterior_root_validity_iff
    (m : state.carrier) (outside : ¬node.region m) :
    T1T2Collapse (markedTowerPhysicalGraftRelation state node loopless graph) m ↔
      T1T2Collapse state.relation m := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have old := common_entry_outside_quotient_iff state.vertices node.entry state.header m
    (entry_from_child (descent_hierarchy hierarchy node.descent)) state.strong
    (original_tower_node_strong state node) node.outsideHeader state.headerValid outside
  have fresh := common_entry_outside_quotient_iff state.vertices node.entry state.header m
    (marked_tower_graft_ENTIRE_original_common_entry state node loopless graph)
    (marked_tower_graft_ENTIRE_original_physical_strong state node loopless graph)
    (marked_tower_graft_ENTIRE_original_physical_body_strong state node loopless graph)
    node.outsideHeader (marked_tower_graft_ENTIRE_original_header_valid state node loopless graph) outside
  rw [marked_tower_graft_ENTIRE_block_quotient state node loopless graph] at fresh
  exact fresh.trans old.symm

theorem marked_tower_graft_ENTIRE_original_entry_root_validity_iff :
    T1T2Collapse (markedTowerPhysicalGraftRelation state node loopless graph) node.entry.val ↔
      T1T2Collapse state.relation node.entry.val := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have old := common_entry_header_quotient_iff state.vertices node.entry state.header
    (entry_from_child (descent_hierarchy hierarchy node.descent)) state.strong
    (original_tower_node_strong state node) node.outsideHeader state.headerValid
  have fresh := common_entry_header_quotient_iff state.vertices node.entry state.header
    (marked_tower_graft_ENTIRE_original_common_entry state node loopless graph)
    (marked_tower_graft_ENTIRE_original_physical_strong state node loopless graph)
    (marked_tower_graft_ENTIRE_original_physical_body_strong state node loopless graph)
    node.outsideHeader (marked_tower_graft_ENTIRE_original_header_valid state node loopless graph)
  rw [marked_tower_graft_ENTIRE_block_quotient state node loopless graph] at fresh
  exact fresh.trans old.symm

theorem marked_tower_graft_ENTIRE_ALL_original_physical_marks_valid
    (original : state.AllMarksValid)
    (accepted : (markedTowerVaryingState (node.returnState state) graph.val).AllMarksValid) :
    (markedTowerPhysicalGraftState state node loopless graph).AllMarksValid := by
  let assembled := markedTowerPhysicalGraftState state node loopless graph
  have ports := marked_tower_graft_ENTIRE_original_common_entry state node loopless graph
  have strong := marked_tower_graft_ENTIRE_original_physical_strong state node loopless graph
  have body := marked_tower_graft_ENTIRE_original_physical_body_strong state node loopless graph
  have quotient := marked_tower_graft_ENTIRE_block_quotient state node loopless graph
  intro m marked
  change state.marks m at marked
  have outer := strong_block_quotient_reducible state.vertices.elements state.vertices.complete
    ⟨node.entry.val,node.entry.property⟩ (original_tower_node_strong state node) (state.strong m) (original m marked)
  rw [←quotient] at outer
  by_cases inside : node.region m
  · have collapsed : blockVertex node.region m=none := block_vertex_none.mpr inside
    rw [collapsed] at outer
    let a : {v // node.region v} := ⟨m,inside⟩
    by_cases entry : a=node.entry
    · have same : m=node.entry.val := congrArg Subtype.val entry
      rw [same]
      apply (common_entry_header_quotient_iff state.vertices node.entry state.header ports strong body
        node.outsideHeader (marked_tower_graft_ENTIRE_original_header_valid state node loopless graph)).mpr
      exact outer
    · have inner := accepted (some a) (show (node.returnState state).marks (some a) from ⟨marked,entry⟩)
      change T1T2Collapse graph.val.val (some a) at inner
      rw [←marked_tower_graft_ENTIRE_return_graph state node loopless graph] at inner
      apply (finite_collapse_iff_hu state.vertices.elements state.vertices.complete (strong m)).mpr
      exact peel_hu_sufficiency state.vertices.elements state.vertices.complete ports strong body
        (collapse_hu outer) (collapse_hu inner)
  · exact (common_entry_outside_quotient_iff state.vertices node.entry state.header m ports strong body
      node.outsideHeader (marked_tower_graft_ENTIRE_original_header_valid state node loopless graph) inside).mpr outer

variable (cells : MarkedTowerIndependentAboveCellChoices (node.returnState state) loopless
  (some (markedLevelLabel (node.returnState state) none)))

theorem marked_tower_independent_graft_ENTIRE_ALL_original_physical_marks_valid
    (original : state.AllMarksValid)
    (accepted : MarkedTowerIndependentAboveCoreSpec (node.returnState state) loopless
      (some (markedLevelLabel (node.returnState state) none)) cells) :
    (markedTowerPhysicalGraftState state node loopless
      (markedTowerIndependentCellsPhysicalGraftChoice state node loopless cells)).AllMarksValid := by
  have native := (marked_tower_above_independent_ENTIRE_original_graph_core_iff
    (node.returnState state) loopless (some (markedLevelLabel (node.returnState state) none)) cells).mpr accepted
  apply marked_tower_graft_ENTIRE_ALL_original_physical_marks_valid state node loopless _ original
  exact native.1
end

section
variable (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
variable (loopless : Loopless (node.returnState state).relation)
variable (graph : MarkedTowerPhysicalGraftChoices state node loopless)

theorem marked_tower_graft_ENTIRE_descendant_routing
    (newNode : HierarchyDescent (markedTowerPhysicalGraftRelation state node loopless graph)
      (fun _ => True) state.header node.region node.entry.val)
    {T : state.carrier → Prop} {e : state.carrier}
    (path : HierarchyDescent (markedTowerPhysicalGraftRelation state node loopless graph)
      (fun _ => True) state.header T e) :
    (∀ a,T a → node.region a) ∨ HierarchyDescent state.relation (fun _ => True) state.header T e := by
  let E := markedTowerPhysicalGraftRelation state node loopless graph
  have oldHierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have newHierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (marked_tower_graft_ENTIRE_original_physical_strong state node loopless graph state.header)).mp
      (marked_tower_graft_ENTIRE_original_header_valid state node loopless graph)
  have oldFlow : FlowOn state.relation (fun _ => True) state.header :=
    fun a _ => reach_mono (fun _ _ h => ⟨trivial,trivial,h⟩) (state.strong state.header a)
  have newFlow : FlowOn E (fun _ => True) state.header :=
    fun a _ => reach_mono (fun _ _ h => ⟨trivial,trivial,h⟩)
      (marked_tower_graft_ENTIRE_original_physical_strong state node loopless graph state.header a)
  induction path with
  | self => exact Or.inr .self
  | @child P p t d parent member different entry certificate ih =>
    rcases ih with contained | oldParent
    · exact Or.inl (fun a h => contained a h.1)
    · by_cases atNode : node.region p
      · have contained := (hierarchy_descent_header_membership_iff newHierarchy newFlow parent newNode).mp atNode
        exact Or.inl (fun a h => contained a h.1)
      · have sameChild : ChildRegion E P p t=ChildRegion state.relation P p t := by
          rcases hierarchy_descents_laminar newHierarchy newFlow newNode parent with within | within | disjoint
          · exact marked_tower_graft_ENTIRE_parent_child_region state node loopless graph P within p atNode t
          · exact False.elim (atNode (within p (descent_header_in newHierarchy parent)))
          · have sameInside : inside E P=inside state.relation P := by
              funext a b
              apply propext
              apply and_congr_right
              intro ha
              apply and_congr_right
              intro _
              exact marked_tower_graft_ENTIRE_exterior_arcs state node loopless graph a b
                (Or.inl (fun hn => disjoint a hn ha))
            unfold ChildRegion
            rw [sameInside]
        have childPath : HierarchyDescent E (fun _ => True) state.header (ChildRegion E P p t) d :=
          .child parent member different entry certificate
        rcases hierarchy_descents_laminar newHierarchy newFlow newNode childPath with within | within | disjoint
        · right
          have exterior : ∀ a b,¬ChildRegion E P p t a → ChildRegion E P p t b →
              ¬node.region a ∨ ¬node.region b := by
            intro a b ha hb
            exact Or.inl (fun hn => ha (within a hn))
          have ports : ∀ a b,¬ChildRegion state.relation P p t a → ChildRegion state.relation P p t b →
              state.relation a b → b=d := by
            intro a b ha hb edge
            have absent : ¬ChildRegion E P p t a := fun h => ha (sameChild ▸ h)
            have present : ChildRegion E P p t b := sameChild.symm ▸ hb
            exact (entry_from_child certificate) a b absent present
              ((marked_tower_graft_ENTIRE_exterior_arcs state node loopless graph a b (exterior a b absent present)).mpr edge)
          have oldEntry : ChildRegion state.relation P p t d := sameChild ▸ entry
          have hierarchy := descent_hierarchy oldHierarchy oldParent
          cases hierarchy with
          | node rootIn ambient headers headersIn children =>
            have chosen := children t member different
            have equality := common_entry_unique (S := ChildRegion state.relation P p t)
              (root := p) (fun h => h.2.1 rfl) oldEntry
              (reach_mono (fun _ _ h => h.2.2) (descent_flow oldFlow oldParent d oldEntry.1))
              ports (entry_from_child chosen)
            rw [←equality] at chosen
            rw [sameChild]
            exact .child oldParent member different oldEntry chosen
        · exact Or.inl within
        · right
          have ports : ∀ a b,¬ChildRegion state.relation P p t a → ChildRegion state.relation P p t b →
              state.relation a b → b=d := by
            intro a b ha hb edge
            have absent : ¬ChildRegion E P p t a := fun h => ha (sameChild ▸ h)
            have present : ChildRegion E P p t b := sameChild.symm ▸ hb
            exact (entry_from_child certificate) a b absent present
              ((marked_tower_graft_ENTIRE_exterior_arcs state node loopless graph a b
                (Or.inr (fun hn => disjoint b hn present))).mpr edge)
          have oldEntry : ChildRegion state.relation P p t d := sameChild ▸ entry
          have hierarchy := descent_hierarchy oldHierarchy oldParent
          cases hierarchy with
          | node rootIn ambient headers headersIn children =>
            have chosen := children t member different
            have equality := common_entry_unique (S := ChildRegion state.relation P p t)
              (root := p) (fun h => h.2.1 rfl) oldEntry
              (reach_mono (fun _ _ h => h.2.2) (descent_flow oldFlow oldParent d oldEntry.1))
              ports (entry_from_child chosen)
            rw [←equality] at chosen
            rw [sameChild]
            exact .child oldParent member different oldEntry chosen

theorem marked_tower_graft_ENTIRE_original_core_shape
    (newNode : HierarchyDescent (markedTowerPhysicalGraftRelation state node loopless graph)
      (fun _ => True) state.header node.region node.entry.val)
    (original : CoreSelfcoreShape state)
    (accepted : CoreSelfcoreShape (markedTowerVaryingState (node.returnState state) graph.val)) :
    CoreSelfcoreShape (markedTowerPhysicalGraftState state node loopless graph) := by
  intro T e path outside clean
  rcases marked_tower_graft_ENTIRE_descendant_routing state node loopless graph newNode path with subset | old
  · have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
      (marked_tower_graft_ENTIRE_original_physical_strong state node loopless graph state.header)).mp
        (marked_tower_graft_ENTIRE_original_header_valid state node loopless graph)
    have flow : FlowOn (markedTowerPhysicalGraftRelation state node loopless graph) (fun _ => True) state.header :=
      fun a _ => reach_mono (fun _ _ h => ⟨trivial,trivial,h⟩)
        (marked_tower_graft_ENTIRE_original_physical_strong state node loopless graph state.header a)
    have localPath := hierarchy_descents_rebase hierarchy flow newNode path subset
    rcases descent_top_or_outside localPath with ⟨same,header⟩ | absent
    · subst T
      exact original node.region node.entry.val node.descent node.outsideHeader clean
    · let returned := markedTowerPhysicalGraftReturnedBody state node loopless graph
      have actualCore : CoreSelfcoreShape (selfcoreMarkedReturnState
          (subtypeListing state.vertices node.region) node.entry returned (fun a => state.marks a.val)) := by
        intro U f descent missing unmarked
        apply accepted U f descent missing
        intro q member marked
        apply unmarked q member
        cases q with
        | none => exact marked
        | some a => exact marked
      have bodyCore := (selfcore_actual_return_ENTIRE_core_iff_native_body_core
        (subtypeListing state.vertices node.region) node.entry returned (fun a => state.marks a.val)).mp actualCore
      obtain ⟨member,native⟩ := selfcore_physical_cell_hierarchy_descents_native_subtype
        state.vertices node.entry e localPath
      have sameRelation : inducedRelation (markedTowerPhysicalGraftRelation state node loopless graph) node.region =
          (selfcoreMarkedReturnBodyState (subtypeListing state.vertices node.region) node.entry returned
            (fun a => state.marks a.val)).relation := by
        funext a b
        simp only [inducedRelation, markedTowerPhysicalGraftRelation, dite_eq_left a.property,
          dite_eq_left b.property]
        rfl
      rw [sameRelation] at native
      obtain ⟨a,single⟩ := bodyCore (fun a => T a.val) ⟨e,member⟩ native absent
        (fun a present => clean a.val present)
      refine ⟨a.val,?_⟩
      funext b
      apply propext
      constructor
      · intro present
        exact congrArg Subtype.val ((Iff.of_eq (congrFun single ⟨b,subset b present⟩)).mp present)
      · intro equality
        subst b
        exact (Iff.of_eq (congrFun single a)).mpr rfl
  · exact original T e old outside clean
end

section AncestorCore
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (loopless : Loopless (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)).relation)
variable (cells : MarkedTowerIndependentAboveCellChoices
  (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless
  (some (markedLevelLabel (OriginalTowerReturnNode.returnState state
    (markedTowerOriginalAncestorNode state d ancestor positive)) none)))

theorem marked_tower_independent_graft_ENTIRE_original_ancestor_joint_core
    (originalMarks : state.AllMarksValid) (originalCore : CoreSelfcoreShape state)
    (accepted : MarkedTowerIndependentAboveCoreSpec
      (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless
      (some (markedLevelLabel (OriginalTowerReturnNode.returnState state
        (markedTowerOriginalAncestorNode state d ancestor positive)) none)) cells) :
    (markedTowerPhysicalGraftState state (markedTowerOriginalAncestorNode state d ancestor positive) loopless
      (markedTowerIndependentCellsPhysicalGraftChoice state
        (markedTowerOriginalAncestorNode state d ancestor positive) loopless cells)).AllMarksValid ∧
    CoreSelfcoreShape (markedTowerPhysicalGraftState state
      (markedTowerOriginalAncestorNode state d ancestor positive) loopless
      (markedTowerIndependentCellsPhysicalGraftChoice state
        (markedTowerOriginalAncestorNode state d ancestor positive) loopless cells)) := by
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let graph := markedTowerIndependentCellsPhysicalGraftChoice state node loopless cells
  let fresh := markedTowerPhysicalGraftState state node loopless graph
  let frame := markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph
  have newNode : HierarchyDescent (markedTowerPhysicalGraftRelation state node loopless graph)
      (fun _ => True) state.header node.region node.entry.val := by
    exact tower_ancestor_frame_node fresh frame d (by omega)
  have native := (marked_tower_above_independent_ENTIRE_original_graph_core_iff
    (node.returnState state) loopless (some (markedLevelLabel (node.returnState state) none)) cells).mpr accepted
  exact ⟨marked_tower_independent_graft_ENTIRE_ALL_original_physical_marks_valid state node loopless cells originalMarks accepted,
    marked_tower_graft_ENTIRE_original_core_shape state node loopless graph newNode originalCore native.2⟩
end AncestorCore

section
variable (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
variable (loopless : Loopless (node.returnState state).relation)
variable (graph : MarkedTowerPhysicalGraftChoices state node loopless)

theorem marked_tower_graft_ENTIRE_whole_core_derives_return_core
    (newNode : HierarchyDescent (markedTowerPhysicalGraftRelation state node loopless graph)
      (fun _ => True) state.header node.region node.entry.val)
    (whole : CoreSelfcoreShape (markedTowerPhysicalGraftState state node loopless graph)) :
    CoreSelfcoreShape (markedTowerVaryingState (node.returnState state) graph.val) := by
  let returned := markedTowerPhysicalGraftReturnedBody state node loopless graph
  have nativeCore : CoreSelfcoreShape (selfcoreMarkedReturnBodyState
      (subtypeListing state.vertices node.region) node.entry returned (fun a => state.marks a.val)) := by
    intro P e path outside clean
    have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
      (marked_tower_graft_ENTIRE_original_physical_strong state node loopless graph state.header)).mp
        (marked_tower_graft_ENTIRE_original_header_valid state node loopless graph)
    have localHierarchy := descent_hierarchy hierarchy newNode
    have localFlow : FlowOn (markedTowerPhysicalGraftRelation state node loopless graph) node.region node.entry.val :=
      fun a member => marked_tower_graft_ENTIRE_original_physical_body_strong state node loopless graph
        node.entry.val a node.entry.property member
    have sameRelation : inducedRelation (markedTowerPhysicalGraftRelation state node loopless graph) node.region =
        (selfcoreMarkedReturnBodyState (subtypeListing state.vertices node.region) node.entry returned
          (fun a => state.marks a.val)).relation := by
      funext a b
      simp only [inducedRelation, markedTowerPhysicalGraftRelation, dite_eq_left a.property,
        dite_eq_left b.property]
      rfl
    rw [←sameRelation] at path
    have localPath := original_native_subtype_hierarchy_descent_ambient_lift node.entry localHierarchy localFlow P e path
    have fullPath := descent_trans newNode localPath
    obtain ⟨a,single⟩ := whole (nativeHierarchyRegionImage node.region P) e.val fullPath
      (fun ⟨member,_⟩ => node.outsideHeader member)
      (fun b ⟨member,present⟩ => clean ⟨b,member⟩ present)
    have atEntry := descent_header_in localHierarchy localPath
    have chosen : e.val=a := (Iff.of_eq (congrFun single e.val)).mp atEntry
    refine ⟨e,?_⟩
    funext b
    apply propext
    constructor
    · intro present
      apply Subtype.ext
      exact ((Iff.of_eq (congrFun single b.val)).mp ⟨b.property,present⟩).trans chosen.symm
    · intro same
      subst b
      exact atEntry.choose_spec
  have actual := (selfcore_actual_return_ENTIRE_core_iff_native_body_core
    (subtypeListing state.vertices node.region) node.entry returned (fun a => state.marks a.val)).mpr nativeCore
  intro P e path outside clean
  apply actual P e path outside
  intro q member marked
  apply clean q member
  cases q with
  | none => exact marked
  | some a => exact marked

theorem marked_tower_graft_ENTIRE_whole_return_core_iff
    (newNode : HierarchyDescent (markedTowerPhysicalGraftRelation state node loopless graph)
      (fun _ => True) state.header node.region node.entry.val)
    (original : CoreSelfcoreShape state) :
    CoreSelfcoreShape (markedTowerPhysicalGraftState state node loopless graph) ↔
    CoreSelfcoreShape (markedTowerVaryingState (node.returnState state) graph.val) :=
  ⟨marked_tower_graft_ENTIRE_whole_core_derives_return_core state node loopless graph newNode,
    marked_tower_graft_ENTIRE_original_core_shape state node loopless graph newNode original⟩
end

section AcceptedPhysicalCensus
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (loopless : Loopless (OriginalTowerReturnNode.returnState state
  (markedTowerOriginalAncestorNode state d ancestor positive)).relation)

abbrev MarkedTowerReturnAcceptedPhysicalGraphs :=
  {E : MarkedTowerPhysicalGraftGraphs state (markedTowerOriginalAncestorNode state d ancestor positive) loopless //
    let graph := markedTowerPhysicalGraftExtract state (markedTowerOriginalAncestorNode state d ancestor positive) loopless E
    (markedTowerVaryingState (OriginalTowerReturnNode.returnState state
      (markedTowerOriginalAncestorNode state d ancestor positive)) graph.val).AllMarksValid ∧
      CoreSelfcoreShape (markedTowerVaryingState (OriginalTowerReturnNode.returnState state
        (markedTowerOriginalAncestorNode state d ancestor positive)) graph.val)}

noncomputable def markedTowerReturnAcceptedPhysicalLabels :
    LabelIso {graph : MarkedTowerPhysicalGraftChoices state (markedTowerOriginalAncestorNode state d ancestor positive) loopless //
      (markedTowerVaryingState (OriginalTowerReturnNode.returnState state
        (markedTowerOriginalAncestorNode state d ancestor positive)) graph.val).AllMarksValid ∧
      CoreSelfcoreShape (markedTowerVaryingState (OriginalTowerReturnNode.returnState state
        (markedTowerOriginalAncestorNode state d ancestor positive)) graph.val)}
      (MarkedTowerReturnAcceptedPhysicalGraphs state d ancestor positive loopless) where
  forward graph := ⟨markedTowerPhysicalGraftAssemble state _ loopless graph.val,by
    dsimp only
    rw [marked_tower_graft_ENTIRE_assemble_extract]
    exact graph.property⟩
  backward E := ⟨markedTowerPhysicalGraftExtract state _ loopless E.val,E.property⟩
  left_inverse graph := Subtype.ext (marked_tower_graft_ENTIRE_assemble_extract state _ loopless graph.val)
  right_inverse E := Subtype.ext (marked_tower_graft_ENTIRE_extract_assemble state _ loopless E.val)

noncomputable def markedTowerReturnAcceptedPhysicalListing :
    FiniteListing (MarkedTowerReturnAcceptedPhysicalGraphs state d ancestor positive loopless) :=
  let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
  let original := markedTowerOriginalAboveAcceptedGraphListing parent loopless
    (some (markedLevelLabel parent none)) none (by change none ≠ some _; simp)
  let labels := markedTowerReturnAcceptedPhysicalLabels state d ancestor positive loopless
  listingFromCover (original.elements.map labels.forward)
    (fun E => List.mem_map.mpr ⟨labels.backward E,original.complete _,labels.right_inverse E⟩)

theorem marked_tower_return_accepted_ENTIRE_physical_graph_native_census :
    let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
    let ret := some (markedLevelLabel parent none)
    (finiteCardinality ⟨markedTowerReturnAcceptedPhysicalListing state d ancestor positive loopless⟩ : Int) =
      if MarkedTowerIndependentLevelCoreBase parent then
        ((markedLevelVertices parent).elements.map (markedTowerAboveAcceptedChildLiftSum parent loopless ret)).prod else 0 := by
  dsimp only
  rw [cardinality_bijection
    ⟨markedTowerReturnAcceptedPhysicalListing state d ancestor positive loopless⟩
    ⟨markedTowerOriginalAboveAcceptedGraphListing _ loopless _ none (by change none ≠ some _; simp)⟩
    (markedTowerReturnAcceptedPhysicalLabels state d ancestor positive loopless).backward
    (markedTowerReturnAcceptedPhysicalLabels state d ancestor positive loopless).forward
    (markedTowerReturnAcceptedPhysicalLabels state d ancestor positive loopless).right_inverse
    (markedTowerReturnAcceptedPhysicalLabels state d ancestor positive loopless).left_inverse]
  exact marked_tower_original_ENTIRE_accepted_ancestor_graph_native_lift_census state d ancestor positive loopless

theorem marked_tower_return_accepted_ENTIRE_physical_graph_joint_core
    (originalMarks : state.AllMarksValid) (originalCore : CoreSelfcoreShape state)
    (E : MarkedTowerReturnAcceptedPhysicalGraphs state d ancestor positive loopless) :
    let graph := markedTowerPhysicalGraftExtract state (markedTowerOriginalAncestorNode state d ancestor positive) loopless E.val
    (markedTowerPhysicalGraftState state (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph).AllMarksValid ∧
      CoreSelfcoreShape (markedTowerPhysicalGraftState state
        (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph) := by
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let graph := markedTowerPhysicalGraftExtract state node loopless E.val
  let fresh := markedTowerPhysicalGraftState state node loopless graph
  let frame := markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph
  have newNode : HierarchyDescent (markedTowerPhysicalGraftRelation state node loopless graph)
      (fun _ => True) state.header node.region node.entry.val :=
    tower_ancestor_frame_node fresh frame d (by omega)
  exact ⟨marked_tower_graft_ENTIRE_ALL_original_physical_marks_valid state node loopless graph originalMarks E.property.1,
    marked_tower_graft_ENTIRE_original_core_shape state node loopless graph newNode originalCore E.property.2⟩
end AcceptedPhysicalCensus

theorem original_tower_ALL_proper_node_step_binding (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (q : MarkedLevelVertex (node.returnState state))
    (different : q ≠ markedLevelLabel (node.returnState state) (node.returnState state).header)
    (noFresh : q ≠ markedLevelLabel (node.returnState state) none) :
    ∃ next : OriginalTowerReturnNode state,
      next.region = originalTowerChildRegion state node q ∧
      ∃ iso : GraphIso ((markedLevelChildBlock (node.returnState state) q different).returnState (node.returnState state)).relation
        (next.returnState state).relation,
        iso.forward ((markedLevelChildBlock (node.returnState state) q different).returnState (node.returnState state)).header =
          (next.returnState state).header ∧
        ∀ v, ((markedLevelChildBlock (node.returnState state) q different).returnState (node.returnState state)).marks v ↔
          (next.returnState state).marks (iso.forward v) := by
  obtain ⟨witness, d, entry, region, value⟩ := original_tower_proper_child_node_exists state node q different noFresh
  let child := node.returnState state
  have member : markedLevelLabel child (some d) = q := by
    rw [← entry]
    exact (marked_level_entry_spec child q).1
  have noFresh := Ne.symm noFresh
  have path : HierarchyDescent state.relation (fun _ => True) state.header
      (originalTowerChildRegion state node q) d.val := by
    simpa only [region, value] using witness.descent
  let next : OriginalTowerReturnNode state := {
    region := originalTowerChildRegion state node q
    entry := ⟨d.val, d, rfl, member⟩
    descent := path
    outsideHeader := by
      rintro ⟨a, same, _⟩
      exact node.outsideHeader (same ▸ a.property) }
  let nativeBlock := markedLevelChildBlock child q different
  let native := nativeBlock.returnState child
  let labels := originalTowerChildLabels state node q noFresh
  let graph := originalTowerChildReturnIso state node q noFresh d member
  have nativeEntry : nativeBlock.entry = ⟨some d, member⟩ := Subtype.ext entry
  let iso : GraphIso native.relation (next.returnState state).relation := {
    forward := graph.forward
    backward := graph.backward
    left_inverse := graph.left_inverse
    right_inverse := graph.right_inverse
    edge_iff := by
      intro a b
      change returnRelation child.relation (fun v => markedLevelLabel child v = q) nativeBlock.entry a b ↔ _
      rw [nativeEntry]
      exact graph.edge_iff a b }
  refine ⟨next, rfl, iso, ?_, ?_⟩
  · change Option.map labels.forward (some nativeBlock.entry) = some ⟨d.val, d, rfl, member⟩
    rw [nativeEntry]
    rfl
  · intro v
    cases v with
    | none => exact Iff.rfl
    | some a =>
      rcases a with ⟨a, selected⟩
      cases a with
      | none => exact False.elim (noFresh selected)
      | some a =>
        have parentEntry : a ≠ node.entry := by
          intro same
          have root : markedLevelLabel child child.header = q := by
            rw [same] at selected
            exact selected
          exact different root.symm
        change ((state.marks a.val ∧ a ≠ node.entry) ∧
          (⟨some a, selected⟩ : {v : child.carrier // markedLevelLabel child v = q}) ≠ nativeBlock.entry) ↔
          state.marks a.val ∧ (⟨a.val, a, rfl, selected⟩ : {v // originalTowerChildRegion state node q v}) ≠ next.entry
        rw [nativeEntry]
        constructor
        · rintro ⟨⟨marked, _⟩, notEntry⟩
          refine ⟨marked, ?_⟩
          intro same
          have values := congrArg (fun v : {v // originalTowerChildRegion state node q v} => v.val) same
          change a.val = d.val at values
          exact notEntry (Subtype.ext (congrArg some (Subtype.ext values)))
        · rintro ⟨marked, notEntry⟩
          refine ⟨⟨marked, parentEntry⟩, ?_⟩
          intro same
          have values : a.val = d.val := congrArg Subtype.val (Option.some.inj (congrArg Subtype.val same))
          exact notEntry (Subtype.ext values)



theorem marked_tower_return_ALL_marks_transport
    (first second : MarkedStrongState.{u}) (iso : GraphIso first.relation second.relation)
    (marks : ∀ a,first.marks a ↔ second.marks (iso.forward a))
    (valid : first.AllMarksValid) : second.AllMarksValid := by
  intro a marked
  have original := valid (iso.backward a) ((marks (iso.backward a)).mpr (by simpa only [iso.right_inverse] using marked))
  have moved := iso_hu iso (collapse_hu original)
  rw [iso.right_inverse] at moved
  exact (finite_collapse_iff_hu second.vertices.elements second.vertices.complete (second.strong a)).mpr moved

theorem original_tower_node_ENTIRE_physical_ext (state : MarkedStrongState.{u})
    (first second : OriginalTowerReturnNode state)
    (region : first.region=second.region) (entry : first.entry.val=second.entry.val) : first=second := by
  cases first
  cases second
  dsimp only at region entry
  cases region
  have same := Subtype.ext entry
  cases same
  rfl

theorem original_tower_ENTIRE_node_ALL_marks_valid (state : MarkedStrongState.{u})
    (valid : state.AllMarksValid) (node : OriginalTowerReturnNode state) :
    (node.returnState state).AllMarksValid := by
  have all : ∀ T e,(path : HierarchyDescent state.relation (fun _ => True) state.header T e) →
      (outside : ¬T state.header) →
      (OriginalTowerReturnNode.returnState state ⟨T,⟨e,descent_header_in
        ((hierarchy_characterization state.vertices.elements state.vertices.complete
          (state.strong state.header)).mp state.headerValid) path⟩,path,outside⟩).AllMarksValid := by
    intro T e path
    induction path with
    | self => intro outside; exact False.elim (outside trivial)
    | @child P p t e parent member different entry certificate ih =>
      intro outside
      have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
        (state.strong state.header)).mp state.headerValid
      let current : OriginalTowerReturnNode state := ⟨_,⟨e,entry⟩,.child parent member different entry certificate,outside⟩
      rcases descent_top_or_outside parent with ⟨same,header⟩ | absent
      · subst P; subst p
        let q := markedLevelLabel state t
        have ne : q≠markedLevelLabel state state.header := fun same => different ((marked_level_root_fiber state t).mp same)
        have region : (fun a => markedLevelLabel state a=q)=current.region := by
          rw [marked_level_child_fiber state t different]
          exact (child_region_global_scc (S := fun _ => True) (fun _ _ impossible _ _ => False.elim (impossible trivial)) trivial).symm
        let top := originalTowerLevelChildNode state q ne
        have topRegion : top.region=current.region := region
        have ports := entry_from_child certificate
        have topHierarchy := descent_hierarchy hierarchy top.descent
        have topIn : current.region top.entry.val := topRegion ▸ top.entry.property
        have equality : top.entry.val=e := common_entry_unique
          (S := current.region) (root := state.header) outside topIn (state.strong _ _)
          (by rw [←topRegion]; exact entry_from_child topHierarchy) ports
        have sameNode : top=current := original_tower_node_ENTIRE_physical_ext state top current topRegion equality
        have native := (marked_level_peel_states_iff state (markedLevelChildBlock state q ne)).mp valid
        have inherited := native.2
        rw [←original_tower_level_child_state_exact state q ne] at inherited
        change (top.returnState state).AllMarksValid at inherited
        rw [sameNode] at inherited
        exact inherited
      · let previous : OriginalTowerReturnNode state := ⟨P,⟨p,descent_header_in hierarchy parent⟩,parent,absent⟩
        have parentValid : (previous.returnState state).AllMarksValid := ih absent
        let m : {a // previous.region a} := ⟨t,member⟩
        let q := markedLevelLabel (previous.returnState state) (some m)
        have mne : m≠previous.entry := fun same => different (congrArg Subtype.val same)
        have ne : q≠markedLevelLabel (previous.returnState state) (previous.returnState state).header :=
          fun same => mne (Option.some.inj ((marked_level_root_fiber (previous.returnState state) (some m)).mp same))
        have noFresh : q≠markedLevelLabel (previous.returnState state) none := by
          intro same
          have impossible := (original_tower_return_fresh_fiber state previous (some m)).mp same
          cases impossible
        obtain ⟨next,nextRegion,iso,roots,marks⟩ := original_tower_ALL_proper_node_step_binding state previous q ne noFresh
        have region : originalTowerChildRegion state previous q=current.region := by
          funext a
          apply propext
          constructor
          · rintro ⟨b,same,selected⟩
            subst a
            exact (marked_tower_original_node_ENTIRE_physical_child_fiber state previous m mne (some b)).mp selected
          · intro selected
            exact ⟨⟨a,selected.1⟩,rfl,
              (marked_tower_original_node_ENTIRE_physical_child_fiber state previous m mne (some ⟨a,selected.1⟩)).mpr selected⟩
        have fullRegion : next.region=current.region := nextRegion.trans region
        have topIn : current.region next.entry.val := fullRegion ▸ next.entry.property
        have ports := entry_from_child certificate
        have nextHierarchy := descent_hierarchy hierarchy next.descent
        have equality : next.entry.val=e := common_entry_unique
          (S := current.region) (root := p) (fun h => h.2.1 rfl) topIn
          (reach_mono (fun _ _ edge => edge.2.2) (descent_flow
            (fun a _ => reach_mono (fun _ _ hit => ⟨trivial,trivial,hit⟩) (state.strong state.header a)) parent _ topIn.1))
          (by rw [←fullRegion]; exact entry_from_child nextHierarchy) ports
        have sameNode : next=current := original_tower_node_ENTIRE_physical_ext state next current fullRegion equality
        have native := ((marked_level_peel_states_iff (previous.returnState state)
          (markedLevelChildBlock (previous.returnState state) q ne)).mp parentValid).2
        have transported := marked_tower_return_ALL_marks_transport _ _ iso marks native
        rw [sameNode] at transported
        exact transported
  exact all node.region node.entry.val node.descent node.outsideHeader

section FullAcceptedGraft
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (loopless : Loopless (OriginalTowerReturnNode.returnState state
  (markedTowerOriginalAncestorNode state d ancestor positive)).relation)

theorem marked_tower_graft_ENTIRE_original_ancestor_joint_core_iff
    (originalMarks : state.AllMarksValid) (originalCore : CoreSelfcoreShape state)
    (graph : MarkedTowerPhysicalGraftChoices state (markedTowerOriginalAncestorNode state d ancestor positive) loopless) :
    let node := markedTowerOriginalAncestorNode state d ancestor positive
    ((markedTowerPhysicalGraftState state node loopless graph).AllMarksValid ∧
      CoreSelfcoreShape (markedTowerPhysicalGraftState state node loopless graph)) ↔
    ((markedTowerVaryingState (node.returnState state) graph.val).AllMarksValid ∧
      CoreSelfcoreShape (markedTowerVaryingState (node.returnState state) graph.val)) := by
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let fresh := markedTowerPhysicalGraftState state node loopless graph
  let frame := markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph
  have newNode : HierarchyDescent fresh.relation (fun _ => True) fresh.header node.region node.entry.val :=
    tower_ancestor_frame_node fresh frame d (by omega)
  constructor
  · rintro ⟨valid,core⟩
    let actual : OriginalTowerReturnNode fresh := ⟨node.region,node.entry,newNode,node.outsideHeader⟩
    have returned := original_tower_ENTIRE_node_ALL_marks_valid fresh valid actual
    have nativeValid : (markedTowerVaryingState (node.returnState state) graph.val).AllMarksValid := by
      intro a marked
      have inherited := returned a (by cases a <;> exact marked)
      change T1T2Collapse (returnRelation (markedTowerPhysicalGraftRelation state node loopless graph) node.region node.entry) a at inherited
      rw [marked_tower_graft_ENTIRE_return_graph state node loopless graph] at inherited
      exact inherited
    exact ⟨nativeValid,marked_tower_graft_ENTIRE_whole_core_derives_return_core state node loopless graph newNode core⟩
  · rintro ⟨valid,core⟩
    exact ⟨marked_tower_graft_ENTIRE_ALL_original_physical_marks_valid state node loopless graph originalMarks valid,
      marked_tower_graft_ENTIRE_original_core_shape state node loopless graph newNode originalCore core⟩

abbrev MarkedTowerWholeJointCorePhysicalGraphs :=
  {E : MarkedTowerPhysicalGraftGraphs state (markedTowerOriginalAncestorNode state d ancestor positive) loopless //
    let graph := markedTowerPhysicalGraftExtract state (markedTowerOriginalAncestorNode state d ancestor positive) loopless E
    let fresh := markedTowerPhysicalGraftState state (markedTowerOriginalAncestorNode state d ancestor positive) loopless graph
    fresh.AllMarksValid ∧ CoreSelfcoreShape fresh}

noncomputable def markedTowerWholeJointCorePhysicalLabels
    (originalMarks : state.AllMarksValid) (originalCore : CoreSelfcoreShape state) :
    LabelIso (MarkedTowerWholeJointCorePhysicalGraphs state d ancestor positive loopless)
      (MarkedTowerReturnAcceptedPhysicalGraphs state d ancestor positive loopless) where
  forward E := ⟨E.val,(marked_tower_graft_ENTIRE_original_ancestor_joint_core_iff
    state d ancestor positive loopless originalMarks originalCore _).mp E.property⟩
  backward E := ⟨E.val,(marked_tower_graft_ENTIRE_original_ancestor_joint_core_iff
    state d ancestor positive loopless originalMarks originalCore _).mpr E.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

noncomputable def markedTowerWholeJointCorePhysicalListing
    (originalMarks : state.AllMarksValid) (originalCore : CoreSelfcoreShape state) :
    FiniteListing (MarkedTowerWholeJointCorePhysicalGraphs state d ancestor positive loopless) :=
  let original := markedTowerReturnAcceptedPhysicalListing state d ancestor positive loopless
  let labels := markedTowerWholeJointCorePhysicalLabels state d ancestor positive loopless originalMarks originalCore
  listingFromCover (original.elements.map labels.backward)
    (fun E => List.mem_map.mpr ⟨labels.forward E,original.complete _,labels.left_inverse E⟩)

theorem marked_tower_whole_joint_core_ENTIRE_physical_graph_native_census
    (originalMarks : state.AllMarksValid) (originalCore : CoreSelfcoreShape state) :
    let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
    let ret := some (markedLevelLabel parent none)
    (finiteCardinality ⟨markedTowerWholeJointCorePhysicalListing state d ancestor positive loopless originalMarks originalCore⟩ : Int) =
      if MarkedTowerIndependentLevelCoreBase parent then
        ((markedLevelVertices parent).elements.map (markedTowerAboveAcceptedChildLiftSum parent loopless ret)).prod else 0 := by
  dsimp only
  rw [cardinality_bijection
    ⟨markedTowerWholeJointCorePhysicalListing state d ancestor positive loopless originalMarks originalCore⟩
    ⟨markedTowerReturnAcceptedPhysicalListing state d ancestor positive loopless⟩
    (markedTowerWholeJointCorePhysicalLabels state d ancestor positive loopless originalMarks originalCore).forward
    (markedTowerWholeJointCorePhysicalLabels state d ancestor positive loopless originalMarks originalCore).backward
    (markedTowerWholeJointCorePhysicalLabels state d ancestor positive loopless originalMarks originalCore).left_inverse
    (markedTowerWholeJointCorePhysicalLabels state d ancestor positive loopless originalMarks originalCore).right_inverse]
  exact marked_tower_return_accepted_ENTIRE_physical_graph_native_census state d ancestor positive loopless
end FullAcceptedGraft

section HistogramCensus
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (loopless : Loopless (OriginalTowerReturnNode.returnState state
  (markedTowerOriginalAncestorNode state d ancestor positive)).relation)
variable (originalMarks : state.AllMarksValid) (originalCore : CoreSelfcoreShape state)

noncomputable def markedTowerWholeJointCoreAcceptedCellsLabels :=
  let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
  let ret := some (markedLevelLabel parent none)
  (markedTowerWholeJointCorePhysicalLabels state d ancestor positive loopless originalMarks originalCore).trans
    ((markedTowerReturnAcceptedPhysicalLabels state d ancestor positive loopless).symm.trans
      ((markedTowerOriginalAboveCoreIndependentCellsLabels parent loopless ret none
        (by change none ≠ some _; simp)).trans (markedTowerAboveCoreCellsAcceptedLabels parent loopless ret)))

noncomputable def markedTowerWholeJointCoreActualHistogram
    (E : MarkedTowerWholeJointCorePhysicalGraphs state d ancestor positive loopless) : Fin (d+1) → Nat :=
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let graph := markedTowerPhysicalGraftExtract state node loopless E.val
  towerAncestorHistogram (markedTowerPhysicalGraftState state node loopless graph) d
    (markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph)

include originalMarks originalCore in
theorem marked_tower_whole_joint_core_ENTIRE_actual_histogram_fiber_iff
    (E : MarkedTowerWholeJointCorePhysicalGraphs state d ancestor positive loopless) (mandatory : Nat) :
    markedTowerWholeJointCoreActualHistogram state d ancestor positive loopless E =
      markedTowerAncestorInheritedSignatureKey state d ancestor mandatory ↔
    let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
    let q := markedTowerAncestorCanonicalChild state d ancestor positive
    let cells := (markedTowerWholeJointCoreAcceptedCellsLabels state d ancestor positive loopless originalMarks originalCore).forward E
    markedTowerAboveChildMandatorySize parent loopless (some (markedLevelLabel parent none)) q (cells.val q).fst.val=mandatory := by
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let graph := markedTowerPhysicalGraftExtract state node loopless E.val
  let cells := markedTowerPhysicalGraftIndependentCells state node loopless graph
  have same := marked_tower_graft_ENTIRE_independent_cells_extraction_assembly state node loopless graph
  have exactFiber := marked_tower_independent_graft_ENTIRE_actual_signature_fiber_iff
    state d ancestor positive loopless cells mandatory
  rw [same] at exactFiber
  exact exactFiber

noncomputable def markedTowerWholeHistogramCellListing (mandatory : Nat)
    (q : MarkedLevelVertex (OriginalTowerReturnNode.returnState state
      (markedTowerOriginalAncestorNode state d ancestor positive))) :=
  let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
  let ret := some (markedLevelLabel parent none)
  subtypeListing (markedTowerAboveAcceptedCellListing parent loopless ret q)
    (fun cell => q=markedTowerAncestorCanonicalChild state d ancestor positive →
      markedTowerAboveChildMandatorySize parent loopless ret q cell.fst.val=mandatory)

noncomputable def markedTowerWholeHistogramCellsListing (mandatory : Nat) :=
  let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
  subtypeListing (generalPiListing (markedLevelVertices parent)
    (markedTowerWholeHistogramCellListing state d ancestor positive loopless mandatory))
    (fun _ => MarkedTowerIndependentLevelCoreBase parent)

noncomputable def markedTowerWholeHistogramFiberLabels (mandatory : Nat) :
    LabelIso {E : MarkedTowerWholeJointCorePhysicalGraphs state d ancestor positive loopless //
      markedTowerWholeJointCoreActualHistogram state d ancestor positive loopless E=
        markedTowerAncestorInheritedSignatureKey state d ancestor mandatory}
    {cells : ∀ q,{cell : MarkedTowerAboveAcceptedCellChoices
      (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless
      (some (markedLevelLabel (OriginalTowerReturnNode.returnState state
        (markedTowerOriginalAncestorNode state d ancestor positive)) none)) q //
      q=markedTowerAncestorCanonicalChild state d ancestor positive →
        markedTowerAboveChildMandatorySize
          (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless
          (some (markedLevelLabel (OriginalTowerReturnNode.returnState state
            (markedTowerOriginalAncestorNode state d ancestor positive)) none)) q cell.fst.val=mandatory} //
      MarkedTowerIndependentLevelCoreBase
        (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive))} := by
  let labels := markedTowerWholeJointCoreAcceptedCellsLabels state d ancestor positive loopless originalMarks originalCore
  refine {
    forward := fun E => ⟨fun q => ⟨(labels.forward E.val).val q,?_⟩,(labels.forward E.val).property⟩
    backward := fun cells => ⟨labels.backward ⟨fun q => (cells.val q).val,cells.property⟩,?_⟩
    left_inverse := ?_
    right_inverse := ?_}
  · intro same
    subst q
    exact (marked_tower_whole_joint_core_ENTIRE_actual_histogram_fiber_iff state d ancestor positive loopless
      originalMarks originalCore E.val mandatory).mp E.property
  · apply (marked_tower_whole_joint_core_ENTIRE_actual_histogram_fiber_iff state d ancestor positive loopless
      originalMarks originalCore _ mandatory).mpr
    change markedTowerAboveChildMandatorySize _ _ _ _
      ((labels.forward (labels.backward ⟨fun q => (cells.val q).val,cells.property⟩)).val _).fst.val=mandatory
    rw [labels.right_inverse]
    exact (cells.val _).property rfl
  · intro E
    apply Subtype.ext
    exact labels.left_inverse E.val
  · intro cells
    apply Subtype.ext
    funext q
    apply Subtype.ext
    exact congrArg (fun x => (x.val q)) (labels.right_inverse ⟨fun q => (cells.val q).val,cells.property⟩)


noncomputable def markedTowerWholeActualHistogramFiberListing (mandatory : Nat) :=
  subtypeListing (markedTowerWholeJointCorePhysicalListing state d ancestor positive loopless originalMarks originalCore)
    (fun E => markedTowerWholeJointCoreActualHistogram state d ancestor positive loopless E=
      markedTowerAncestorInheritedSignatureKey state d ancestor mandatory)

theorem marked_tower_whole_joint_core_ENTIRE_actual_histogram_fiber_cell_product (mandatory : Nat) :
    let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
    finiteCardinality ⟨markedTowerWholeActualHistogramFiberListing state d ancestor positive loopless originalMarks originalCore mandatory⟩ =
      if MarkedTowerIndependentLevelCoreBase parent then
        ((markedLevelVertices parent).elements.map (fun q => finiteCardinality
          ⟨markedTowerWholeHistogramCellListing state d ancestor positive loopless mandatory q⟩)).prod else 0 := by
  let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
  let all := generalPiListing (markedLevelVertices parent)
    (markedTowerWholeHistogramCellListing state d ancestor positive loopless mandatory)
  let selected := subtypeListing all (fun _ => MarkedTowerIndependentLevelCoreBase parent)
  let labels := markedTowerWholeHistogramFiberLabels state d ancestor positive loopless originalMarks originalCore mandatory
  have moved := cardinality_bijection
    ⟨markedTowerWholeActualHistogramFiberListing state d ancestor positive loopless originalMarks originalCore mandatory⟩
    ⟨selected⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  dsimp only
  rw [moved,cardinality_from_listing ⟨selected⟩ selected]
  rw [show selected.elements.length = selectionSize all.elements (fun _ => MarkedTowerIndependentLevelCoreBase parent) from
    selection_size_listing all (fun _ => MarkedTowerIndependentLevelCoreBase parent)]

  by_cases valid : MarkedTowerIndependentLevelCoreBase parent
  · rw [ite_eq_left valid]
    have count : selectionSize all.elements (fun _ => MarkedTowerIndependentLevelCoreBase parent)=all.elements.length := by
      simp [selectionSize,valid]
    rw [count,←cardinality_from_listing ⟨all⟩ all]
    exact cardinality_pi_general (markedLevelVertices parent)
      (fun q => ⟨markedTowerWholeHistogramCellListing state d ancestor positive loopless mandatory q⟩) ⟨all⟩
  · change selectionSize all.elements (fun _ => MarkedTowerIndependentLevelCoreBase parent) =
      if MarkedTowerIndependentLevelCoreBase parent then _ else 0
    simp [selectionSize,valid]

noncomputable def markedTowerAcceptedCellChildFilterLabels
    (parent : MarkedStrongState.{u}) (noLoops : Loopless parent.relation)
    (ret : Option (MarkedLevelVertex parent)) (q : MarkedLevelVertex parent)
    (selected : {child : SelfcoreTowerReturnGraph (SelfcoreTowerCell (markedLevelLabel parent) q)
      ⟨markedLevelEntry parent q,(marked_level_entry_spec parent q).1⟩ //
        MarkedTowerAboveAcceptedReturnedChild parent noLoops ret q child} → Prop) :
    LabelIso {cell : MarkedTowerAboveAcceptedCellChoices parent noLoops ret q // selected cell.fst}
      (Σ child : {child : {child : SelfcoreTowerReturnGraph (SelfcoreTowerCell (markedLevelLabel parent) q)
        ⟨markedLevelEntry parent q,(marked_level_entry_spec parent q).1⟩ //
          MarkedTowerAboveAcceptedReturnedChild parent noLoops ret q child} // selected child},
        markedTowerIndependentChildSources (R := MarkedTowerTargetSlot parent q ret) child.val.val
          (fun a => MarkedTowerAboveExit parent noLoops ret a.val)) where
  forward cell := ⟨⟨cell.val.fst,cell.property⟩,cell.val.snd⟩
  backward cell := ⟨⟨cell.fst.val,cell.snd⟩,cell.fst.property⟩
  left_inverse cell := by cases cell; rfl
  right_inverse cell := by cases cell; rfl

noncomputable def markedTowerWholeHistogramChildrenListing (mandatory : Nat)
    (q : MarkedLevelVertex (OriginalTowerReturnNode.returnState state
      (markedTowerOriginalAncestorNode state d ancestor positive))) :=
  let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
  let ret := some (markedLevelLabel parent none)
  subtypeListing (markedTowerAboveAcceptedChildrenListing parent loopless ret q)
    (fun child => q=markedTowerAncestorCanonicalChild state d ancestor positive →
      markedTowerAboveChildMandatorySize parent loopless ret q child.val=mandatory)

noncomputable def markedTowerWholeHistogramNativeChildLiftSum (mandatory : Nat)
    (q : MarkedLevelVertex (OriginalTowerReturnNode.returnState state
      (markedTowerOriginalAncestorNode state d ancestor positive))) : Int :=
  let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
  let ret := some (markedLevelLabel parent none)
  ((markedTowerWholeHistogramChildrenListing state d ancestor positive loopless mandatory q).elements.map
    (fun child => standaloneSelfcoreLift
      (levelActualNonReturnDegree (markedLevelVertices parent) (markedLevelRelation parent) ret q)
      (markedTowerPhysicalFreeExitCount parent loopless q ret)
      (markedTowerAboveChildMandatorySize parent loopless ret q child.val.val))).sum

theorem marked_tower_whole_histogram_ENTIRE_cell_native_lift_sum (mandatory : Nat)
    (q : MarkedLevelVertex (OriginalTowerReturnNode.returnState state
      (markedTowerOriginalAncestorNode state d ancestor positive))) :
    (finiteCardinality ⟨markedTowerWholeHistogramCellListing state d ancestor positive loopless mandatory q⟩ : Int) =
      markedTowerWholeHistogramNativeChildLiftSum state d ancestor positive loopless mandatory q := by
  let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
  let ret := some (markedLevelLabel parent none)
  let children := markedTowerWholeHistogramChildrenListing state d ancestor positive loopless mandatory q
  let sources := fun child : {child : {child : SelfcoreTowerReturnGraph (SelfcoreTowerCell (markedLevelLabel parent) q)
      ⟨markedLevelEntry parent q,(marked_level_entry_spec parent q).1⟩ //
        MarkedTowerAboveAcceptedReturnedChild parent loopless ret q child} //
      q=markedTowerAncestorCanonicalChild state d ancestor positive →
        markedTowerAboveChildMandatorySize parent loopless ret q child.val=mandatory} =>
    markedTowerAboveIndependentCellSourcesListing parent loopless ret q child.val.val child.val.property.1
  let all := sigmaListing children sources
  let labels := markedTowerAcceptedCellChildFilterLabels parent loopless ret q
    (fun child => q=markedTowerAncestorCanonicalChild state d ancestor positive →
      markedTowerAboveChildMandatorySize parent loopless ret q child.val=mandatory)
  have moved := cardinality_bijection
    ⟨markedTowerWholeHistogramCellListing state d ancestor positive loopless mandatory q⟩ ⟨all⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have count := cardinality_sigma children (fun child => ⟨sources child⟩) ⟨all⟩
  rw [moved,count,←sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro child _
  exact marked_tower_above_independent_ENTIRE_child_native_lift_count parent loopless ret q child.val.val child.val.property.1

theorem marked_tower_whole_joint_core_ENTIRE_actual_histogram_fiber_native_census (mandatory : Nat) :
    let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
    (finiteCardinality ⟨markedTowerWholeActualHistogramFiberListing state d ancestor positive loopless originalMarks originalCore mandatory⟩ : Int) =
      if MarkedTowerIndependentLevelCoreBase parent then
        ((markedLevelVertices parent).elements.map
          (markedTowerWholeHistogramNativeChildLiftSum state d ancestor positive loopless mandatory)).prod else 0 := by
  dsimp only
  rw [marked_tower_whole_joint_core_ENTIRE_actual_histogram_fiber_cell_product state d ancestor positive loopless originalMarks originalCore mandatory]
  let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
  by_cases valid : MarkedTowerIndependentLevelCoreBase parent
  · rw [ite_eq_left valid,ite_eq_left valid,←product_map_nat_cast]
    apply congrArg List.prod
    apply List.map_congr_left
    intro q _
    exact marked_tower_whole_histogram_ENTIRE_cell_native_lift_sum state d ancestor positive loopless mandatory q
  · rw [ite_eq_right valid,ite_eq_right valid]
    rfl

end HistogramCensus

theorem tower_physical_ENTIRE_minimum_exit_graph_iso_transport
    (first second : MarkedStrongState.{u}) (iso : GraphIso first.relation second.relation)
    {depth : Nat} (aFrame : TowerPhysicalAncestorFrame first depth)
    (bFrame : TowerPhysicalAncestorFrame second depth)
    (regions : ∀ i a,bFrame.region i (iso.forward a) ↔ aFrame.region i a)
    (a : first.carrier) :
    towerPhysicalMinimumExit second bFrame (iso.forward a)=towerPhysicalMinimumExit first aFrame a := by
  unfold towerPhysicalMinimumExit
  congr 1
  funext i
  unfold towerPhysicalLayerHit
  have equivalent : (∃ b, TowerPhysicalAncestorLayer second bFrame i b ∧ second.relation (iso.forward a) b) ↔
      (∃ b, TowerPhysicalAncestorLayer first aFrame i b ∧ first.relation a b) := by
    constructor
    · rintro ⟨b,layer,edge⟩
      refine ⟨iso.backward b,?_,?_⟩
      · have same := regions i.val (iso.backward b)
        have next := regions (i.val+1) (iso.backward b)
        simp only [iso.right_inverse] at same next
        exact ⟨same.mp layer.1,fun member => layer.2 (next.mpr member)⟩
      · exact (iso.edge_iff a (iso.backward b)).mpr (by simpa only [iso.right_inverse] using edge)
    · rintro ⟨b,layer,edge⟩
      exact ⟨iso.forward b,⟨(regions i.val b).mpr layer.1,
        fun member => layer.2 ((regions (i.val+1) b).mp member)⟩,(iso.edge_iff a b).mp edge⟩
  simp only [equivalent]

theorem tower_ancestor_ENTIRE_actual_histogram_graph_iso_transport
    (first second : MarkedStrongState.{u}) (iso : GraphIso first.relation second.relation)
    (d : Nat) (aFrame : TowerPhysicalAncestorFrame first (d+1))
    (bFrame : TowerPhysicalAncestorFrame second (d+1))
    (regions : ∀ i a,bFrame.region i (iso.forward a) ↔ aFrame.region i a) :
    towerAncestorHistogram second d bFrame=towerAncestorHistogram first d aFrame := by
  let labels := markedSubtypeLabels
    (⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩ : LabelIso first.carrier second.carrier)
    (aFrame.region (d+1)) (bFrame.region (d+1)) (regions (d+1))
  funext i
  unfold towerAncestorHistogram
  symm
  apply selection_size_marked_relabel _ _ labels
  intro a
  change towerPhysicalMinimumExit second bFrame (iso.forward a.val)=some i ↔
    towerPhysicalMinimumExit first aFrame a.val=some i
  rw [tower_physical_ENTIRE_minimum_exit_graph_iso_transport first second iso aFrame bFrame regions]

noncomputable def towerPhysicalAncestorFrameGraphIsoTransport
    (first second : MarkedStrongState.{u}) (iso : GraphIso first.relation second.relation)
    (roots : iso.forward first.header=second.header) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame first depth) : TowerPhysicalAncestorFrame second depth := by
  let region := fun i a => frame.region i (iso.backward a)
  let header := fun i => iso.forward (frame.header i)
  let representative := fun i => iso.forward (frame.representative i)
  have hierarchy := (hierarchy_characterization second.vertices.elements second.vertices.complete
    (second.strong second.header)).mp second.headerValid
  have childEq : ∀ i,i<depth → region (i+1)=
      ChildRegion second.relation (region i) (header i) (representative i) := by
    intro i bound
    have oldHierarchy := (hierarchy_characterization first.vertices.elements first.vertices.complete
      (first.strong first.header)).mp first.headerValid
    have oldParent := descent_hierarchy oldHierarchy (tower_ancestor_frame_node first frame i (by omega))
    have path := marked_core_hierarchy_descent_relabel first second iso roots _ _
      (tower_ancestor_frame_node first frame i (by omega))
    have newParent := descent_hierarchy hierarchy path
    have oldGlobal := child_region_global_scc (entry_from_child oldParent) (frame.proper i bound).1
    have member : region i (representative i) := by
      dsimp only [region,representative]
      simpa only [iso.left_inverse] using (frame.proper i bound).1
    have newGlobal := child_region_global_scc (entry_from_child newParent) member
    dsimp only [region,header,representative] at *
    rw [frame.nextRegion i bound,oldGlobal,newGlobal]
    funext a
    exact propext (graph_iso_deleted_scc_backward iso (frame.header i) (frame.representative i) a).symm
  refine ⟨region,header,representative,?_,?_,?_,childEq,?_,?_⟩
  · dsimp only [region]; rw [frame.initial]
  · dsimp only [header]; rw [frame.initialHeader]; exact roots
  · intro i bound
    refine ⟨?_,fun same => (frame.proper i bound).2 (iso_injective iso same)⟩
    dsimp only [region,representative]
    simpa only [iso.left_inverse] using (frame.proper i bound).1
  · intro i bound
    rw [← childEq i bound]
    dsimp only [region,header]
    simpa only [iso.left_inverse,frame.nextRegion i bound] using frame.nextEntry i bound
  · intro i bound
    rw [← childEq i bound]
    exact descent_hierarchy hierarchy (marked_core_hierarchy_descent_relabel first second iso roots _ _
      (tower_ancestor_frame_node first frame (i+1) (by omega)))

section AllocatedActualHistogram
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (loopless : Loopless (OriginalTowerReturnNode.returnState state
  (markedTowerOriginalAncestorNode state d ancestor positive)).relation)
variable (originalMarks : state.AllMarksValid) (originalCore : CoreSelfcoreShape state)
variable (mandatory : Nat)
variable (frame : MarkedTowerPhysicalLevelFrame state.carrier)
variable (allocation : MarkedTowerPhysicalLabelAllocation state.vertices frame state.marks)

abbrev MarkedTowerWholeActualHistogramGraphs :=
  {E : MarkedTowerWholeJointCorePhysicalGraphs state d ancestor positive loopless //
    markedTowerWholeJointCoreActualHistogram state d ancestor positive loopless E =
      markedTowerAncestorInheritedSignatureKey state d ancestor mandatory}

noncomputable def markedTowerAllocatedHistogramRelation
    (E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory) :=
  transportedRelation (markedTowerPhysicalAllocationGlobalLabels state.vertices frame state.marks allocation).val E.val.val.val

abbrev MarkedTowerAllocatedActualHistogramGraphs :=
  {F : state.carrier → state.carrier → Prop //
    ∃ E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory,
      F=markedTowerAllocatedHistogramRelation state d ancestor positive loopless mandatory frame allocation E}

noncomputable def markedTowerAllocatedActualHistogramGraphLabels :
    LabelIso (MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory)
      (MarkedTowerAllocatedActualHistogramGraphs state d ancestor positive loopless mandatory frame allocation) := by
  let moved := markedTowerAllocatedHistogramRelation state d ancestor positive loopless mandatory frame allocation
  have inject : ∀ E F,moved E=moved F → E=F := by
    intro E F same
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext a b
    have edges := congrFun (congrFun same
      ((markedTowerPhysicalAllocationGlobalLabels state.vertices frame state.marks allocation).val.forward a))
      ((markedTowerPhysicalAllocationGlobalLabels state.vertices frame state.marks allocation).val.forward b)
    simpa only [moved,markedTowerAllocatedHistogramRelation,transportedRelation,
      (markedTowerPhysicalAllocationGlobalLabels state.vertices frame state.marks allocation).val.left_inverse] using edges
  refine {
    forward := fun E => ⟨moved E,⟨E,rfl⟩⟩
    backward := fun F => Classical.choose F.property
    left_inverse := ?_
    right_inverse := ?_ }
  · intro E
    apply inject
    exact (Classical.choose_spec (show ∃ F,moved E=moved F from ⟨E,rfl⟩)).symm
  · intro F
    apply Subtype.ext
    exact (Classical.choose_spec F.property).symm

noncomputable def markedTowerAllocatedActualHistogramGraphListing :=
  let source := markedTowerWholeActualHistogramFiberListing state d ancestor positive loopless originalMarks originalCore mandatory
  let labels := markedTowerAllocatedActualHistogramGraphLabels state d ancestor positive loopless mandatory frame allocation
  listingFromCover (source.elements.map labels.forward)
    (fun F => List.mem_map.mpr ⟨labels.backward F,source.complete _,labels.right_inverse F⟩)


include originalMarks originalCore in
theorem marked_tower_allocated_ENTIRE_actual_histogram_graph_count :
    finiteCardinality ⟨markedTowerAllocatedActualHistogramGraphListing state d ancestor positive loopless
      originalMarks originalCore mandatory frame allocation⟩ =
    finiteCardinality ⟨markedTowerWholeActualHistogramFiberListing state d ancestor positive loopless
      originalMarks originalCore mandatory⟩ := by
  let labels := markedTowerAllocatedActualHistogramGraphLabels state d ancestor positive loopless mandatory frame allocation
  exact cardinality_bijection _ _ labels.backward labels.forward labels.right_inverse labels.left_inverse

noncomputable def markedTowerWholeHistogramAllocationListing :=
  sigmaListing (markedTowerPhysicalLabelAllocationListing state.vertices frame state.marks)
    (markedTowerAllocatedActualHistogramGraphListing state d ancestor positive loopless
      originalMarks originalCore mandatory frame)

include originalMarks originalCore in
theorem marked_tower_whole_histogram_ENTIRE_independent_allocation_native_census :
    let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
    (finiteCardinality ⟨markedTowerWholeHistogramAllocationListing state d ancestor positive loopless
      originalMarks originalCore mandatory frame⟩ : Int) =
    ((boolListing.elements.map (fun color =>
      Factorial (markedTowerPhysicalLabelPool state.vertices frame state.marks color).elements.length /
        (frame.vertices.elements.map (fun q => Factorial
          (tagFiberListing (markedTowerPhysicalLabelPool state.vertices frame state.marks color)
            (fun a => frame.owner a.val) q).elements.length)).prod)).prod *
      ((subtypeListing frame.vertices (fun q => q≠frame.root)).elements.map (fun q =>
        selectionSize (subtypeListing state.vertices (fun a => frame.owner a=q.val)).elements
          (fun a => decide (state.marks a.val)=decide (state.marks (frame.entry q.val))))).prod : Nat) *
    (if MarkedTowerIndependentLevelCoreBase parent then
      ((markedLevelVertices parent).elements.map
        (markedTowerWholeHistogramNativeChildLiftSum state d ancestor positive loopless mandatory)).prod else 0) := by
  dsimp only
  let allocations := markedTowerPhysicalLabelAllocationListing state.vertices frame state.marks
  have count := cardinality_sigma allocations
    (fun allocation => ⟨markedTowerAllocatedActualHistogramGraphListing state d ancestor positive loopless
      originalMarks originalCore mandatory frame allocation⟩)
    ⟨markedTowerWholeHistogramAllocationListing state d ancestor positive loopless originalMarks originalCore mandatory frame⟩
  have each : ∀ allocation,finiteCardinality ⟨markedTowerAllocatedActualHistogramGraphListing state d ancestor positive loopless
      originalMarks originalCore mandatory frame allocation⟩ =
    finiteCardinality ⟨markedTowerWholeActualHistogramFiberListing state d ancestor positive loopless originalMarks originalCore mandatory⟩ :=
    fun allocation => marked_tower_allocated_ENTIRE_actual_histogram_graph_count state d ancestor positive loopless
      originalMarks originalCore mandatory frame allocation
  simp only [each] at count
  rw [sum_map_constant,←cardinality_from_listing ⟨allocations⟩ allocations] at count
  rw [count,Int.natCast_mul,marked_tower_whole_joint_core_ENTIRE_actual_histogram_fiber_native_census state d ancestor positive loopless originalMarks originalCore mandatory,
    marked_tower_physical_ENTIRE_label_allocation_cell_factor_count]

noncomputable def markedTowerWholeHistogramAllocatedState
    (E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory) :=
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let graph := markedTowerPhysicalGraftExtract state node loopless E.val.val
  let fresh := markedTowerPhysicalGraftState state node loopless graph
  selfcoreOrderedMarkedStateRelabel fresh
    (markedTowerPhysicalAllocationGlobalLabels state.vertices frame state.marks allocation).val

noncomputable def markedTowerWholeHistogramAllocatedAncestorFrame
    (E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory) :=
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let graph := markedTowerPhysicalGraftExtract state node loopless E.val.val
  let fresh := markedTowerPhysicalGraftState state node loopless graph
  let labels := (markedTowerPhysicalAllocationGlobalLabels state.vertices frame state.marks allocation).val
  towerPhysicalAncestorFrameGraphIsoTransport fresh (markedTowerWholeHistogramAllocatedState state d ancestor positive loopless mandatory frame allocation E)
    (selfcoreOrderedMarkedStateGraphIso fresh labels) rfl
    (markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph)

 theorem marked_tower_whole_histogram_ENTIRE_allocated_actual_histogram
    (E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory) :
    towerAncestorHistogram (markedTowerWholeHistogramAllocatedState state d ancestor positive loopless mandatory frame allocation E) d
      (markedTowerWholeHistogramAllocatedAncestorFrame state d ancestor positive loopless mandatory frame allocation E) =
      markedTowerAncestorInheritedSignatureKey state d ancestor mandatory := by
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let graph := markedTowerPhysicalGraftExtract state node loopless E.val.val
  let fresh := markedTowerPhysicalGraftState state node loopless graph
  let labels := (markedTowerPhysicalAllocationGlobalLabels state.vertices frame state.marks allocation).val
  have same := tower_ancestor_ENTIRE_actual_histogram_graph_iso_transport fresh
    (markedTowerWholeHistogramAllocatedState state d ancestor positive loopless mandatory frame allocation E)
    (selfcoreOrderedMarkedStateGraphIso fresh labels) d
    (markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph)
    (markedTowerWholeHistogramAllocatedAncestorFrame state d ancestor positive loopless mandatory frame allocation E)
    (by
      intro i a
      change (markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph).region i
        (labels.backward (labels.forward a)) ↔
        (markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph).region i a
      exact Iff.of_eq (congrArg
        (fun b : state.carrier => (markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph).region i b)
        (labels.left_inverse (show state.carrier from a))))
  exact same.trans E.property

 theorem marked_tower_whole_histogram_ENTIRE_allocated_actual_graph_and_joint_core
    (E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory) :
    (markedTowerWholeHistogramAllocatedState state d ancestor positive loopless mandatory frame allocation E).relation =
      markedTowerAllocatedHistogramRelation state d ancestor positive loopless mandatory frame allocation E ∧
    (markedTowerWholeHistogramAllocatedState state d ancestor positive loopless mandatory frame allocation E).AllMarksValid ∧
      CoreSelfcoreShape (markedTowerWholeHistogramAllocatedState state d ancestor positive loopless mandatory frame allocation E) ∧
    (∀ a,(markedTowerWholeHistogramAllocatedState state d ancestor positive loopless mandatory frame allocation E).marks a ↔ state.marks a) := by
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let graph := markedTowerPhysicalGraftExtract state node loopless E.val.val
  let fresh := markedTowerPhysicalGraftState state node loopless graph
  let labels := (markedTowerPhysicalAllocationGlobalLabels state.vertices frame state.marks allocation).val
  let target := markedTowerWholeHistogramAllocatedState state d ancestor positive loopless mandatory frame allocation E
  let iso := selfcoreOrderedMarkedStateGraphIso fresh labels
  have marked : ∀ a,fresh.marks a ↔ target.marks (iso.forward a) := by
    intro a
    change state.marks a ↔ state.marks (labels.backward (labels.forward a))
    exact (Iff.of_eq (congrArg state.marks (labels.left_inverse (show state.carrier from a)))).symm
  refine ⟨?_,(marked_state_joint_validity_relabel fresh target iso marked).mp E.val.property.1,
    marked_core_selfcore_shape_relabel fresh target iso rfl marked E.val.property.2,?_⟩
  · have recovered := congrArg Subtype.val (marked_tower_graft_ENTIRE_extract_assemble state node loopless E.val.val)
    exact congrArg (transportedRelation labels) recovered
  · intro a
    change state.marks (labels.backward a) ↔ state.marks a
    have law := marked_tower_physical_ENTIRE_allocation_global_marks state.vertices frame state.marks allocation (labels.backward a)
    exact law.symm.trans (Iff.of_eq (congrArg state.marks (labels.right_inverse (show state.carrier from a))))

theorem marked_tower_whole_histogram_ENTIRE_allocated_header_pin
    (header : frame.entry frame.root=state.header)
    (E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory) :
    (markedTowerWholeHistogramAllocatedState state d ancestor positive loopless mandatory frame allocation E).header=state.header := by
  change (markedTowerPhysicalAllocationGlobalLabels state.vertices frame state.marks allocation).val.forward state.header=state.header
  exact (congrArg (markedTowerPhysicalAllocationGlobalLabels state.vertices frame state.marks allocation).val.forward header.symm).trans
    ((marked_tower_physical_ENTIRE_allocation_global_entry state.vertices frame state.marks allocation frame.root).trans
      (allocation.headerEntry.trans header))

theorem marked_tower_whole_histogram_ENTIRE_original_allocated_header_pin
    (chosen : MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks)
    (E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory) :
    (markedTowerWholeHistogramAllocatedState state d ancestor positive loopless mandatory
      (markedTowerOriginalPhysicalLevelFrame state) chosen E).header=state.header :=
  marked_tower_whole_histogram_ENTIRE_allocated_header_pin state d ancestor positive loopless mandatory
    (markedTowerOriginalPhysicalLevelFrame state) chosen (marked_level_entry_root state) E

end AllocatedActualHistogram

section ActualCanonicalAllocation
variable (state : MarkedStrongState.{u})
variable (allocation : MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks)

noncomputable def markedTowerCanonicalAllocatedState :=
  selfcoreOrderedMarkedStateRelabel state
    (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val

noncomputable def markedTowerCanonicalAllocatedLevelLabels :
    LabelIso (MarkedLevelVertex state) (MarkedLevelVertex (markedTowerCanonicalAllocatedState state allocation)) :=
  selfcoreOrderedMarkedLevelLabels state
    (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val

theorem marked_tower_canonical_allocation_ENTIRE_actual_owner (a : state.carrier) :
    (markedTowerCanonicalAllocatedLevelLabels state allocation).forward (allocation.owner a)=
      markedLevelLabel (markedTowerCanonicalAllocatedState state allocation) a := by
  let labels := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
  let level := markedTowerCanonicalAllocatedLevelLabels state allocation
  have color := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).property (labels.backward a)
  have coordinate := selfcore_ordered_marked_level_ALL_physical_label_coordinates state labels (labels.backward a)
  change level.forward (markedLevelLabel state (labels.backward a)) = markedLevelLabel (markedTowerCanonicalAllocatedState state allocation) (labels.forward (labels.backward a)) at coordinate
  have owners : markedLevelLabel state (labels.backward a)=allocation.owner a :=
    color.symm.trans (congrArg allocation.owner (labels.right_inverse a))
  exact (congrArg level.forward owners.symm).trans (coordinate.trans
    (congrArg (markedLevelLabel (markedTowerCanonicalAllocatedState state allocation)) (labels.right_inverse a)))

theorem marked_tower_canonical_allocation_ENTIRE_actual_entry (q : MarkedLevelVertex state) :
    markedLevelEntry (markedTowerCanonicalAllocatedState state allocation)
      ((markedTowerCanonicalAllocatedLevelLabels state allocation).forward q)=allocation.entry q := by
  let labels := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
  let target := markedTowerCanonicalAllocatedState state allocation
  let iso := selfcoreOrderedMarkedStateGraphIso state labels
  let level := markedTowerCanonicalAllocatedLevelLabels state allocation
  have coordinates := marked_tower_physical_ENTIRE_allocation_global_entry state.vertices
    (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation q
  by_cases proper : q≠markedLevelLabel state state.header
  · have child : markedLevelTransportChild state target iso q=level.forward q := by
      change markedLevelLabel target (labels.forward (markedLevelEntry state q))=level.forward q
      exact (selfcore_ordered_marked_level_ALL_physical_label_coordinates state labels _).symm.trans
        (congrArg level.forward (marked_level_entry_spec state q).1)
    exact ((congrArg (markedLevelEntry target) child).symm.trans
      (marked_level_transport_child_entry state target iso rfl q proper).symm).trans coordinates
  · have same : q=markedLevelLabel state state.header := Classical.not_not.mp proper
    subst q
    have root := selfcore_ordered_marked_level_ALL_physical_label_coordinates state labels state.header
    exact (congrArg (markedLevelEntry target) root).trans
      ((marked_level_entry_root target).trans ((congrArg labels.forward (marked_level_entry_root state).symm).trans coordinates))

noncomputable def markedTowerCanonicalAllocationActualFrameCoordinates :
    MarkedTowerPhysicalFrameCoordinates
      (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
      (markedTowerOriginalPhysicalLevelFrame state)
      (markedTowerOriginalPhysicalLevelFrame (markedTowerCanonicalAllocatedState state allocation)) where
  quotient := markedTowerCanonicalAllocatedLevelLabels state allocation
  root := selfcore_ordered_marked_level_ALL_physical_label_coordinates state _ state.header
  owner a := selfcore_ordered_marked_level_ALL_physical_label_coordinates state _ a
  entry q := (marked_tower_canonical_allocation_ENTIRE_actual_entry state allocation q).trans
    (marked_tower_physical_ENTIRE_allocation_global_entry state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation q).symm

noncomputable def markedTowerCanonicalAllocatedActualReturnIso (q : MarkedLevelVertex state) :
    GraphIso
      (returnRelation state.relation (fun a => markedLevelLabel state a=q)
        ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩)
      (returnRelation (markedTowerCanonicalAllocatedState state allocation).relation
        (fun a => markedLevelLabel (markedTowerCanonicalAllocatedState state allocation) a=
          (markedTowerCanonicalAllocatedLevelLabels state allocation).forward q)
        ⟨markedLevelEntry (markedTowerCanonicalAllocatedState state allocation)
          ((markedTowerCanonicalAllocatedLevelLabels state allocation).forward q),
          (marked_level_entry_spec (markedTowerCanonicalAllocatedState state allocation) _).1⟩) :=
  markedTowerPhysicalMatchedParentReturnIso (markedTowerCanonicalAllocationActualFrameCoordinates state allocation)
    state.relation (markedTowerCanonicalAllocatedState state allocation).relation
    (selfcoreOrderedMarkedStateGraphIso state _).edge_iff q

 theorem marked_tower_canonical_allocation_ENTIRE_actual_source_columns (a : state.carrier) (q : MarkedLevelVertex state) :
    (markedTowerCanonicalAllocatedState state allocation).relation a (allocation.entry q) ↔
    state.relation
      ((markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val.backward a)
      (markedLevelEntry state q) := by
  let labels := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
  have entry := marked_tower_physical_ENTIRE_allocation_global_entry state.vertices
    (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation q
  change labels.forward (markedLevelEntry state q)=allocation.entry q at entry
  change state.relation (labels.backward a) (labels.backward (allocation.entry q)) ↔ _
  exact Iff.of_eq (congrArg (state.relation (labels.backward a))
    ((congrArg labels.backward entry.symm).trans (labels.left_inverse _)))

theorem marked_tower_canonical_allocation_ENTIRE_actual_return_pins (q : MarkedLevelVertex state) :
    let target := markedTowerCanonicalAllocatedState state allocation
    let level := markedTowerCanonicalAllocatedLevelLabels state allocation
    let iso := markedTowerCanonicalAllocatedActualReturnIso state allocation q
    iso.forward none=none ∧
    iso.forward (some ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩)=
      some ⟨markedLevelEntry target (level.forward q),(marked_level_entry_spec target _).1⟩ ∧
    (∀ v,(match iso.forward v with
      | none => False
      | some a => target.marks a.val ∧ a≠⟨markedLevelEntry target (level.forward q),(marked_level_entry_spec target _).1⟩) ↔
      (match v with
      | none => False
      | some a => state.marks a.val ∧ a≠⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩)) := by
  let target := markedTowerCanonicalAllocatedState state allocation
  let coords := markedTowerCanonicalAllocationActualFrameCoordinates state allocation
  let cell := markedTowerPhysicalMatchedCellLabels coords q
  have point : cell.forward ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩ =
      ⟨markedLevelEntry target (coords.quotient.forward q),(marked_level_entry_spec target _).1⟩ :=
    Subtype.ext (coords.entry q).symm
  refine ⟨rfl,congrArg some point,?_⟩
  intro v
  cases v with
  | none => exact Iff.rfl
  | some a =>
    change target.marks (cell.forward a).val ∧ cell.forward a≠_ ↔ state.marks a.val ∧ a≠_
    have marked : target.marks (cell.forward a).val ↔ state.marks a.val := by
      change state.marks ((markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val.backward
        ((markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val.forward a.val)) ↔ state.marks a.val
      exact Iff.of_eq (congrArg state.marks
        ((markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val.left_inverse a.val))
    apply and_congr marked
    apply not_congr
    constructor
    · intro same
      exact label_iso_injective cell (same.trans point.symm)
    · intro same
      exact (congrArg cell.forward same).trans point

theorem marked_tower_canonical_allocation_ENTIRE_joint_core_header_marks
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    (markedTowerCanonicalAllocatedState state allocation).AllMarksValid ∧
    CoreSelfcoreShape (markedTowerCanonicalAllocatedState state allocation) ∧
    (markedTowerCanonicalAllocatedState state allocation).header=state.header ∧
    (∀ a,(markedTowerCanonicalAllocatedState state allocation).marks a ↔ state.marks a) := by
  let target := markedTowerCanonicalAllocatedState state allocation
  let labels := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
  let iso := selfcoreOrderedMarkedStateGraphIso state labels
  have marked : ∀ a,state.marks a ↔ target.marks (iso.forward a) := by
    intro a
    change state.marks a ↔ state.marks (labels.backward (labels.forward a))
    exact (Iff.of_eq (congrArg state.marks (labels.left_inverse a))).symm
  refine ⟨(marked_state_joint_validity_relabel state target iso marked).mp accepted.1,
    marked_core_selfcore_shape_relabel state target iso rfl marked accepted.2,?_,?_⟩
  · have law := marked_tower_physical_ENTIRE_allocation_global_entry state.vertices
      (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation (markedLevelLabel state state.header)
    exact (congrArg labels.forward (marked_level_entry_root state).symm).trans
      (law.trans (allocation.headerEntry.trans (marked_level_entry_root state)))
  · intro a
    change state.marks (labels.backward a) ↔ state.marks a
    have law := marked_tower_physical_ENTIRE_allocation_global_marks state.vertices
      (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation (labels.backward a)
    exact law.symm.trans (Iff.of_eq (congrArg state.marks (labels.right_inverse a)))

end ActualCanonicalAllocation
section ActualGraftCanonicalAllocation
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (loopless : Loopless (OriginalTowerReturnNode.returnState state
  (markedTowerOriginalAncestorNode state d ancestor positive)).relation)
variable (mandatory : Nat)
variable (E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory)

noncomputable def markedTowerWholeHistogramCanonicalSourceState :=
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  markedTowerPhysicalGraftState state node loopless (markedTowerPhysicalGraftExtract state node loopless E.val.val)

variable (allocation : MarkedTowerPhysicalLabelAllocation
  (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E).vertices
  (markedTowerOriginalPhysicalLevelFrame (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E))
  (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E).marks)

noncomputable def markedTowerWholeHistogramCanonicalAllocatedAncestorFrame :=
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let graph := markedTowerPhysicalGraftExtract state node loopless E.val.val
  let source := markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E
  let target := markedTowerCanonicalAllocatedState source allocation
  let labels := (markedTowerPhysicalAllocationGlobalLabels source.vertices (markedTowerOriginalPhysicalLevelFrame source) source.marks allocation).val
  towerPhysicalAncestorFrameGraphIsoTransport source target (selfcoreOrderedMarkedStateGraphIso source labels) rfl
    (markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph)

 theorem marked_tower_whole_histogram_ENTIRE_canonical_allocated_graft_recovery :
    let source := markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E
    let target := markedTowerCanonicalAllocatedState source allocation
    let level := markedTowerCanonicalAllocatedLevelLabels source allocation
    let labels := (markedTowerPhysicalAllocationGlobalLabels source.vertices (markedTowerOriginalPhysicalLevelFrame source) source.marks allocation).val
    target.AllMarksValid ∧ CoreSelfcoreShape target ∧ target.header=state.header ∧
    (∀ a,target.marks a ↔ state.marks a) ∧
    (∀ a,level.forward (allocation.owner a)=markedLevelLabel target a) ∧
    (∀ q,markedLevelEntry target (level.forward q)=allocation.entry q) ∧
    (∀ a q,target.relation a (allocation.entry q) ↔ source.relation (labels.backward a) (markedLevelEntry source q)) ∧
    towerAncestorHistogram target d
      (markedTowerWholeHistogramCanonicalAllocatedAncestorFrame state d ancestor positive loopless mandatory E allocation)=
        markedTowerAncestorInheritedSignatureKey state d ancestor mandatory := by
  let source := markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E
  let target := markedTowerCanonicalAllocatedState source allocation
  let labels := (markedTowerPhysicalAllocationGlobalLabels source.vertices (markedTowerOriginalPhysicalLevelFrame source) source.marks allocation).val
  have accepted : source.AllMarksValid ∧ CoreSelfcoreShape source := E.val.property
  have pins := marked_tower_canonical_allocation_ENTIRE_joint_core_header_marks source allocation accepted
  refine ⟨pins.1,pins.2.1,pins.2.2.1,pins.2.2.2,
    marked_tower_canonical_allocation_ENTIRE_actual_owner source allocation,
    marked_tower_canonical_allocation_ENTIRE_actual_entry source allocation,
    marked_tower_canonical_allocation_ENTIRE_actual_source_columns source allocation,?_⟩
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let graph := markedTowerPhysicalGraftExtract state node loopless E.val.val
  let oldFrame := markedTowerPhysicalGraftAncestorFrame state d ancestor positive loopless graph
  have same := tower_ancestor_ENTIRE_actual_histogram_graph_iso_transport source target
    (selfcoreOrderedMarkedStateGraphIso source labels) d oldFrame
    (markedTowerWholeHistogramCanonicalAllocatedAncestorFrame state d ancestor positive loopless mandatory E allocation)
    (by
      intro i a
      change oldFrame.region i (labels.backward (labels.forward a)) ↔ oldFrame.region i a
      exact Iff.of_eq (congrArg (oldFrame.region i) (labels.left_inverse a)))
  exact same.trans E.property

end ActualGraftCanonicalAllocation


noncomputable def markedTowerPhysicalRootedDeletedIso
    (first second : MarkedStrongState.{u}) (iso : GraphIso first.relation second.relation)
    (roots : iso.forward first.header=second.header) :
    GraphIso (deleteVertex first.relation first.header) (deleteVertex second.relation second.header) where
  forward := iso.forward
  backward := iso.backward
  left_inverse := iso.left_inverse
  right_inverse := iso.right_inverse
  edge_iff := by
    intro a b
    constructor
    · rintro ⟨notA,notB,edge⟩
      exact ⟨fun same => notA (iso_injective iso (same.trans roots.symm)),
        fun same => notB (iso_injective iso (same.trans roots.symm)),(iso.edge_iff a b).mp edge⟩
    · rintro ⟨notA,notB,edge⟩
      exact ⟨fun same => notA ((congrArg iso.forward same).trans roots),
        fun same => notB ((congrArg iso.forward same).trans roots),(iso.edge_iff a b).mpr edge⟩

noncomputable def markedTowerActualRootedFrameCoordinates
    (first second : MarkedStrongState.{u}) (iso : GraphIso first.relation second.relation)
    (roots : iso.forward first.header=second.header) :
    MarkedTowerPhysicalFrameCoordinates
      ⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩
      (markedTowerOriginalPhysicalLevelFrame first) (markedTowerOriginalPhysicalLevelFrame second) := by
  let level := (markedTowerPhysicalRootedDeletedIso first second iso roots).componentLabels
  have physical : ∀ a,level.forward (markedLevelLabel first a)=markedLevelLabel second (iso.forward a) := fun _ => rfl
  refine ⟨level,(physical first.header).trans (congrArg (markedLevelLabel second) roots),physical,?_⟩
  intro q
  by_cases proper : q≠markedLevelLabel first first.header
  · have child : markedLevelTransportChild first second iso q=level.forward q :=
      (physical (markedLevelEntry first q)).symm.trans (congrArg level.forward (marked_level_entry_spec first q).1)
    exact (congrArg (markedLevelEntry second) child).symm.trans
      (marked_level_transport_child_entry first second iso roots q proper).symm
  · have same : q=markedLevelLabel first first.header := Classical.not_not.mp proper
    subst q
    exact (congrArg (markedLevelEntry second) ((physical first.header).trans (congrArg (markedLevelLabel second) roots))).trans
      ((marked_level_entry_root second).trans (roots.symm.trans (congrArg iso.forward (marked_level_entry_root first).symm)))

section RelativeAllocatedImage
variable (first second : MarkedStrongState.{u})
variable (firstAllocation : MarkedTowerPhysicalLabelAllocation first.vertices (markedTowerOriginalPhysicalLevelFrame first) first.marks)
variable (secondAllocation : MarkedTowerPhysicalLabelAllocation second.vertices (markedTowerOriginalPhysicalLevelFrame second) second.marks)
variable (image : GraphIso (markedTowerCanonicalAllocatedState first firstAllocation).relation
  (markedTowerCanonicalAllocatedState second secondAllocation).relation)
variable (roots : image.forward (markedTowerCanonicalAllocatedState first firstAllocation).header=
  (markedTowerCanonicalAllocatedState second secondAllocation).header)

noncomputable def markedTowerAllocatedImageRelativeLabels :
    LabelIso (MarkedLevelVertex first) (MarkedLevelVertex second) :=
  (markedTowerCanonicalAllocatedLevelLabels first firstAllocation).trans
    ((markedTowerActualRootedFrameCoordinates _ _ image roots).quotient.trans
      (markedTowerCanonicalAllocatedLevelLabels second secondAllocation).symm)

theorem marked_tower_allocated_image_ENTIRE_relative_owners (a : first.carrier) :
    (markedTowerAllocatedImageRelativeLabels first second firstAllocation secondAllocation image roots).forward
      (firstAllocation.owner a)=secondAllocation.owner (image.forward a) := by
  let left := markedTowerCanonicalAllocatedLevelLabels first firstAllocation
  let right := markedTowerCanonicalAllocatedLevelLabels second secondAllocation
  let middle := (markedTowerActualRootedFrameCoordinates _ _ image roots).quotient
  have firstOwner := marked_tower_canonical_allocation_ENTIRE_actual_owner first firstAllocation a
  have secondOwner := marked_tower_canonical_allocation_ENTIRE_actual_owner second secondAllocation (image.forward a)
  have moved := (markedTowerActualRootedFrameCoordinates _ _ image roots).owner a
  change middle.forward (markedLevelLabel (markedTowerCanonicalAllocatedState first firstAllocation) a)=
    markedLevelLabel (markedTowerCanonicalAllocatedState second secondAllocation) (image.forward a) at moved
  change right.backward (middle.forward (left.forward (firstAllocation.owner a)))=secondAllocation.owner (image.forward a)
  exact (congrArg right.backward ((congrArg middle.forward firstOwner).trans (moved.trans secondOwner.symm))).trans
    (right.left_inverse _)

theorem marked_tower_allocated_image_ENTIRE_relative_entries (q : MarkedLevelVertex first) :
    secondAllocation.entry
      ((markedTowerAllocatedImageRelativeLabels first second firstAllocation secondAllocation image roots).forward q)=
        image.forward (firstAllocation.entry q) := by
  let left := markedTowerCanonicalAllocatedLevelLabels first firstAllocation
  let right := markedTowerCanonicalAllocatedLevelLabels second secondAllocation
  let middle := (markedTowerActualRootedFrameCoordinates _ _ image roots).quotient
  let relative := markedTowerAllocatedImageRelativeLabels first second firstAllocation secondAllocation image roots
  have target : right.forward (relative.forward q)=middle.forward (left.forward q) := right.right_inverse _
  have firstEntry := marked_tower_canonical_allocation_ENTIRE_actual_entry first firstAllocation q
  have secondEntry := marked_tower_canonical_allocation_ENTIRE_actual_entry second secondAllocation (relative.forward q)
  have moved := (markedTowerActualRootedFrameCoordinates _ _ image roots).entry (left.forward q)
  change markedLevelEntry (markedTowerCanonicalAllocatedState second secondAllocation) (middle.forward (left.forward q))=
    image.forward (markedLevelEntry (markedTowerCanonicalAllocatedState first firstAllocation) (left.forward q)) at moved
  exact secondEntry.symm.trans ((congrArg (markedLevelEntry (markedTowerCanonicalAllocatedState second secondAllocation)) target).trans
    (moved.trans (congrArg image.forward firstEntry)))

noncomputable def markedTowerAllocatedImageRelativeFrameCoordinates :
    MarkedTowerPhysicalFrameCoordinates
      ⟨image.forward,image.backward,image.left_inverse,image.right_inverse⟩
      (markedTowerPhysicalAllocatedLevelFrame first.vertices (markedTowerOriginalPhysicalLevelFrame first) first.marks firstAllocation)
      (markedTowerPhysicalAllocatedLevelFrame second.vertices (markedTowerOriginalPhysicalLevelFrame second) second.marks secondAllocation) := by
  let relative := markedTowerAllocatedImageRelativeLabels first second firstAllocation secondAllocation image roots
  refine ⟨relative,?_,marked_tower_allocated_image_ENTIRE_relative_owners first second firstAllocation secondAllocation image roots,
    marked_tower_allocated_image_ENTIRE_relative_entries first second firstAllocation secondAllocation image roots⟩
  have firstEntry := marked_tower_canonical_allocation_ENTIRE_actual_entry first firstAllocation (markedLevelLabel first first.header)
  have secondEntry := marked_tower_canonical_allocation_ENTIRE_actual_entry second secondAllocation (markedLevelLabel second second.header)
  have firstRoot := (markedTowerCanonicalAllocationActualFrameCoordinates first firstAllocation).root
  have secondRoot := (markedTowerCanonicalAllocationActualFrameCoordinates second secondAllocation).root
  have middleRoot := (markedTowerActualRootedFrameCoordinates _ _ image roots).root
  change (markedTowerCanonicalAllocatedLevelLabels second secondAllocation).backward
    ((markedTowerActualRootedFrameCoordinates _ _ image roots).quotient.forward
      ((markedTowerCanonicalAllocatedLevelLabels first firstAllocation).forward (markedLevelLabel first first.header)))=
    markedLevelLabel second second.header
  exact (congrArg (markedTowerCanonicalAllocatedLevelLabels second secondAllocation).backward
    ((congrArg (markedTowerActualRootedFrameCoordinates _ _ image roots).quotient.forward firstRoot).trans
      (middleRoot.trans secondRoot.symm))).trans
    ((markedTowerCanonicalAllocatedLevelLabels second secondAllocation).left_inverse _)

theorem marked_tower_allocated_image_ENTIRE_relative_quotient_unique
    (other : LabelIso (MarkedLevelVertex first) (MarkedLevelVertex second))
    (owners : ∀ a,other.forward (firstAllocation.owner a)=secondAllocation.owner (image.forward a)) :
    other=markedTowerAllocatedImageRelativeLabels first second firstAllocation secondAllocation image roots := by
  apply label_iso_ext
  intro q
  have same := owners (firstAllocation.entry q)
  have recovered := marked_tower_allocated_image_ENTIRE_relative_owners first second firstAllocation secondAllocation image roots
    (firstAllocation.entry q)
  exact (congrArg other.forward (firstAllocation.entryIn q)).symm.trans
    (same.trans (recovered.symm.trans (congrArg
      (markedTowerAllocatedImageRelativeLabels first second firstAllocation secondAllocation image roots).forward
      (firstAllocation.entryIn q))))

theorem marked_tower_allocated_image_ENTIRE_relative_source_columns (a : first.carrier) (q : MarkedLevelVertex first) :
    (markedTowerCanonicalAllocatedState first firstAllocation).relation a (firstAllocation.entry q) ↔
    (markedTowerCanonicalAllocatedState second secondAllocation).relation (image.forward a)
      (secondAllocation.entry ((markedTowerAllocatedImageRelativeLabels first second firstAllocation secondAllocation image roots).forward q)) := by
  rw [marked_tower_allocated_image_ENTIRE_relative_entries first second firstAllocation secondAllocation image roots]
  exact image.edge_iff a (firstAllocation.entry q)

noncomputable def markedTowerAllocatedImageRelativeReturnIso (q : MarkedLevelVertex first) :
    GraphIso
      (returnRelation (markedTowerCanonicalAllocatedState first firstAllocation).relation
        (fun a => firstAllocation.owner a=q) ⟨firstAllocation.entry q,firstAllocation.entryIn q⟩)
      (returnRelation (markedTowerCanonicalAllocatedState second secondAllocation).relation
        (fun a => secondAllocation.owner a=(markedTowerAllocatedImageRelativeLabels first second firstAllocation secondAllocation image roots).forward q)
        ⟨secondAllocation.entry ((markedTowerAllocatedImageRelativeLabels first second firstAllocation secondAllocation image roots).forward q),
          secondAllocation.entryIn _⟩) :=
  markedTowerPhysicalMatchedParentReturnIso
    (markedTowerAllocatedImageRelativeFrameCoordinates first second firstAllocation secondAllocation image roots)
    _ _ image.edge_iff q

theorem marked_tower_allocated_image_ENTIRE_relative_return_pins
    (marks : ∀ a,(markedTowerCanonicalAllocatedState first firstAllocation).marks a ↔
      (markedTowerCanonicalAllocatedState second secondAllocation).marks (image.forward a))
    (q : MarkedLevelVertex first) :
    let relative := markedTowerAllocatedImageRelativeLabels first second firstAllocation secondAllocation image roots
    let moved := markedTowerAllocatedImageRelativeReturnIso first second firstAllocation secondAllocation image roots q
    moved.forward none=none ∧
    moved.forward (some ⟨firstAllocation.entry q,firstAllocation.entryIn q⟩)=
      some ⟨secondAllocation.entry (relative.forward q),secondAllocation.entryIn _⟩ ∧
    (∀ a : Option {a : first.carrier // firstAllocation.owner a=q},
      (match a with
      | none => False
      | some a => (markedTowerCanonicalAllocatedState first firstAllocation).marks a.val ∧ a≠⟨firstAllocation.entry q,firstAllocation.entryIn q⟩) ↔
      (match moved.forward a with
      | none => False
      | some b => (markedTowerCanonicalAllocatedState second secondAllocation).marks b.val ∧ b≠⟨secondAllocation.entry (relative.forward q),secondAllocation.entryIn _⟩)) := by
  let relative := markedTowerAllocatedImageRelativeLabels first second firstAllocation secondAllocation image roots
  let cell := markedTowerPhysicalMatchedCellLabels
    (markedTowerAllocatedImageRelativeFrameCoordinates first second firstAllocation secondAllocation image roots) q
  have point : cell.forward ⟨firstAllocation.entry q,firstAllocation.entryIn q⟩=
      ⟨secondAllocation.entry (relative.forward q),secondAllocation.entryIn _⟩ :=
    Subtype.ext (marked_tower_allocated_image_ENTIRE_relative_entries first second firstAllocation secondAllocation image roots q).symm
  refine ⟨rfl,congrArg some point,?_⟩
  intro a
  cases a with
  | none => exact Iff.rfl
  | some a =>
    change _ ∧ a≠_ ↔ _ ∧ cell.forward a≠_
    apply and_congr (marks a.val)
    apply not_congr
    constructor
    · intro same
      exact (congrArg cell.forward same).trans point
    · intro same
      exact label_iso_injective cell (same.trans point.symm)

end RelativeAllocatedImage

section RelativeImageNativeSlots
variable (first second : MarkedStrongState.{u})
variable (firstAllocation : MarkedTowerPhysicalLabelAllocation first.vertices (markedTowerOriginalPhysicalLevelFrame first) first.marks)
variable (secondAllocation : MarkedTowerPhysicalLabelAllocation second.vertices (markedTowerOriginalPhysicalLevelFrame second) second.marks)
variable (image : GraphIso (markedTowerCanonicalAllocatedState first firstAllocation).relation
  (markedTowerCanonicalAllocatedState second secondAllocation).relation)
variable (roots : image.forward (markedTowerCanonicalAllocatedState first firstAllocation).header=
  (markedTowerCanonicalAllocatedState second secondAllocation).header)

theorem marked_tower_allocated_image_ENTIRE_relative_child_slots (q : MarkedLevelVertex first) :
    markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame first) q ↔
    markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame second)
      ((markedTowerAllocatedImageRelativeLabels first second firstAllocation secondAllocation image roots).forward q) := by
  let coords := markedTowerAllocatedImageRelativeFrameCoordinates first second firstAllocation secondAllocation image roots
  have proper : q≠(markedTowerOriginalPhysicalLevelFrame first).root ↔
      coords.quotient.forward q≠(markedTowerOriginalPhysicalLevelFrame second).root := by
    constructor
    · intro different same
      exact different (label_iso_injective coords.quotient (same.trans coords.root.symm))
    · intro different same
      exact different ((congrArg coords.quotient.forward same).trans coords.root)
  have moved := and_congr proper (marked_tower_physical_matched_ALL_fat_cells coords q)
  exact (marked_tower_physical_ENTIRE_allocated_native_slot_colors first.vertices
    (markedTowerOriginalPhysicalLevelFrame first) first.marks firstAllocation q).2.trans
    (moved.trans (marked_tower_physical_ENTIRE_allocated_native_slot_colors second.vertices
      (markedTowerOriginalPhysicalLevelFrame second) second.marks secondAllocation (coords.quotient.forward q)).2.symm)

theorem marked_tower_allocated_image_ENTIRE_own_level_name_recovery
    (reference : LabelIso (MarkedLevelVertex first) (MarkedLevelVertex second))
    (convention : ∀ q,¬ markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame first) q →
      secondAllocation.entry (reference.forward q)=image.forward (firstAllocation.entry q)) :
    ∀ q,¬ markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame first) q →
      (markedTowerAllocatedImageRelativeLabels first second firstAllocation secondAllocation image roots).forward q=reference.forward q := by
  intro q own
  have entries := (marked_tower_allocated_image_ENTIRE_relative_entries first second firstAllocation secondAllocation image roots q).trans
    (convention q own).symm
  exact (secondAllocation.entryIn _).symm.trans ((congrArg secondAllocation.owner entries).trans (secondAllocation.entryIn _))

end RelativeImageNativeSlots

section ActualGraphChildNames
variable (state : MarkedStrongState.{u})
variable (allocation : MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks)

theorem marked_tower_canonical_allocation_ENTIRE_header :
    (markedTowerCanonicalAllocatedState state allocation).header=allocation.entry (markedLevelLabel state state.header) := by
  let labels := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
  change labels.forward state.header=allocation.entry (markedLevelLabel state state.header)
  exact (congrArg labels.forward (marked_level_entry_root state).symm).trans
    (marked_tower_physical_ENTIRE_allocation_global_entry state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation _)

def MarkedTowerAllocatedActualChildNameFiber :=
  {owner : state.carrier → MarkedLevelVertex state //
    owner (markedTowerCanonicalAllocatedState state allocation).header=markedLevelLabel state state.header ∧
    (∀ a b,owner a=owner b ↔
      markedLevelLabel (markedTowerCanonicalAllocatedState state allocation) a=
        markedLevelLabel (markedTowerCanonicalAllocatedState state allocation) b) ∧
    (∀ q,∃ a,owner a=q) ∧
    ∀ q,¬ markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) q → owner (allocation.entry q)=q}

theorem marked_tower_allocated_actual_ENTIRE_partition (a b : state.carrier) :
    allocation.owner a=allocation.owner b ↔
      markedLevelLabel (markedTowerCanonicalAllocatedState state allocation) a=
        markedLevelLabel (markedTowerCanonicalAllocatedState state allocation) b := by
  let level := markedTowerCanonicalAllocatedLevelLabels state allocation
  have first := marked_tower_canonical_allocation_ENTIRE_actual_owner state allocation a
  have second := marked_tower_canonical_allocation_ENTIRE_actual_owner state allocation b
  exact ⟨fun same => first.symm.trans ((congrArg level.forward same).trans second),
    fun same => label_iso_injective level (first.trans (same.trans second.symm))⟩

noncomputable def markedTowerAllocatedActualChildNameFiberLabels :
    LabelIso (MarkedTowerAllocatedActualChildNameFiber state allocation)
      (MarkedTowerPhysicalChildSlotNaming
        (markedTowerPhysicalAllocatedLevelFrame state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation)) where
  forward naming := ⟨⟨naming.val,by
    refine ⟨?_,?_,naming.property.2.2.1⟩
    · change naming.val (allocation.entry (markedLevelLabel state state.header))=markedLevelLabel state state.header
      exact (congrArg naming.val (marked_tower_canonical_allocation_ENTIRE_header state allocation)).symm.trans naming.property.1
    · intro a b
      exact (naming.property.2.1 a b).trans (marked_tower_allocated_actual_ENTIRE_partition state allocation a b).symm⟩,by
    intro q own
    exact naming.property.2.2.2 q (fun child => own
      ((marked_tower_physical_ENTIRE_allocated_native_slot_colors state.vertices
        (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation q).2.mp child))⟩
  backward naming := ⟨naming.val.val,by
    refine ⟨?_,?_,naming.val.property.2.2,?_⟩
    · exact (congrArg naming.val.val (marked_tower_canonical_allocation_ENTIRE_header state allocation)).trans naming.val.property.1
    · intro a b
      exact (naming.val.property.2.1 a b).trans (marked_tower_allocated_actual_ENTIRE_partition state allocation a b)
    · intro q own
      exact naming.property q (fun child => own
        ((marked_tower_physical_ENTIRE_allocated_native_slot_colors state.vertices
          (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation q).2.mpr child))⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

noncomputable def markedTowerAllocatedActualChildNameFiberListing :
    FiniteListing (MarkedTowerAllocatedActualChildNameFiber state allocation) :=
  selfcoreOrderedListingRelabel
    (markedTowerPhysicalChildSlotNamingListing
      (markedTowerPhysicalAllocatedLevelFrame state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation))
    (markedTowerAllocatedActualChildNameFiberLabels state allocation).symm

theorem marked_tower_allocated_actual_ENTIRE_child_name_fiber_J_factorial :
    finiteCardinality ⟨markedTowerAllocatedActualChildNameFiberListing state allocation⟩=
      Factorial (selectionSize (markedLevelVertices state).elements
        (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state))) := by
  let frame := markedTowerPhysicalAllocatedLevelFrame state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation
  have transfer := cardinality_bijection ⟨markedTowerAllocatedActualChildNameFiberListing state allocation⟩
    ⟨markedTowerPhysicalChildSlotNamingListing frame⟩
    (markedTowerAllocatedActualChildNameFiberLabels state allocation).forward
    (markedTowerAllocatedActualChildNameFiberLabels state allocation).backward
    (markedTowerAllocatedActualChildNameFiberLabels state allocation).left_inverse
    (markedTowerAllocatedActualChildNameFiberLabels state allocation).right_inverse
  refine transfer.trans ((marked_tower_physical_ENTIRE_child_slot_naming_J_factorial frame).trans ?_)
  have predicates : markedTowerPhysicalChildSlots frame=
      markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) := by
    funext q
    exact propext (marked_tower_physical_ENTIRE_allocated_native_slot_colors state.vertices
      (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation q).2.symm
  change Factorial (selectionSize (markedLevelVertices state).elements (markedTowerPhysicalChildSlots frame))=_
  exact congrArg Factorial (congrArg (selectionSize (markedLevelVertices state).elements) predicates)

noncomputable def markedTowerAllocatedActualNamedFrame
    (naming : MarkedTowerAllocatedActualChildNameFiber state allocation) :=
  let frame := markedTowerPhysicalAllocatedLevelFrame state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation
  markedTowerPhysicalFrameReindex frame
    (markedTowerPhysicalQuotientNamingLabels frame
      ((markedTowerAllocatedActualChildNameFiberLabels state allocation).forward naming).val).val

noncomputable def markedTowerAllocatedActualNamedFrameCoordinates
    (naming : MarkedTowerAllocatedActualChildNameFiber state allocation) :
    MarkedTowerPhysicalFrameCoordinates ⟨id,id,fun _ => rfl,fun _ => rfl⟩
      (markedTowerOriginalPhysicalLevelFrame (markedTowerCanonicalAllocatedState state allocation))
      (markedTowerAllocatedActualNamedFrame state allocation naming) := by
  let frame := markedTowerPhysicalAllocatedLevelFrame state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation
  let names := (markedTowerAllocatedActualChildNameFiberLabels state allocation).forward naming
  let labels := (markedTowerPhysicalQuotientNamingLabels frame names.val).val
  let level := markedTowerCanonicalAllocatedLevelLabels state allocation
  refine ⟨level.symm.trans labels,?_,?_,?_⟩
  · have actualRoot := (markedTowerCanonicalAllocationActualFrameCoordinates state allocation).root
    change labels.forward (level.backward (markedLevelLabel (markedTowerCanonicalAllocatedState state allocation)
      (markedTowerCanonicalAllocatedState state allocation).header))=labels.forward (markedLevelLabel state state.header)
    exact congrArg labels.forward ((congrArg level.backward actualRoot).symm.trans (level.left_inverse _))
  · intro a
    change labels.forward (level.backward (markedLevelLabel (markedTowerCanonicalAllocatedState state allocation) a))=
      labels.forward (allocation.owner a)
    exact congrArg labels.forward ((congrArg level.backward
      (marked_tower_canonical_allocation_ENTIRE_actual_owner state allocation a)).symm.trans (level.left_inverse _))
  · intro q
    change allocation.entry (labels.backward (labels.forward (level.backward q)))=
      markedLevelEntry (markedTowerCanonicalAllocatedState state allocation) q
    exact (congrArg allocation.entry (labels.left_inverse _)).trans
      ((marked_tower_canonical_allocation_ENTIRE_actual_entry state allocation (level.backward q)).symm.trans
        (congrArg (markedLevelEntry (markedTowerCanonicalAllocatedState state allocation)) (level.right_inverse q)))

noncomputable def markedTowerAllocatedActualNamedReturnIso
    (naming : MarkedTowerAllocatedActualChildNameFiber state allocation)
    (q : MarkedLevelVertex (markedTowerCanonicalAllocatedState state allocation)) :=
  markedTowerPhysicalMatchedParentReturnIso
    (markedTowerAllocatedActualNamedFrameCoordinates state allocation naming)
    (markedTowerCanonicalAllocatedState state allocation).relation
    (markedTowerCanonicalAllocatedState state allocation).relation (fun _ _ => Iff.rfl) q

theorem marked_tower_allocated_actual_ENTIRE_named_graph_recovery
    (naming : MarkedTowerAllocatedActualChildNameFiber state allocation) :
    let target := markedTowerCanonicalAllocatedState state allocation
    let frame := markedTowerAllocatedActualNamedFrame state allocation naming
    let coords := markedTowerAllocatedActualNamedFrameCoordinates state allocation naming
    (∀ a,frame.owner a=naming.val a) ∧
    (∀ a,coords.quotient.forward (markedLevelLabel target a)=naming.val a) ∧
    (∀ a q,target.relation a (frame.entry (coords.quotient.forward q)) ↔
      target.relation a (markedLevelEntry target q)) ∧
    (∀ q,(markedTowerAllocatedActualNamedReturnIso state allocation naming q).forward none=none ∧
      (markedTowerAllocatedActualNamedReturnIso state allocation naming q).forward
        (some ⟨markedLevelEntry target q,(marked_level_entry_spec target q).1⟩)=
          some ⟨frame.entry (coords.quotient.forward q),frame.entryIn _⟩) := by
  let target := markedTowerCanonicalAllocatedState state allocation
  let frame := markedTowerAllocatedActualNamedFrame state allocation naming
  let coords := markedTowerAllocatedActualNamedFrameCoordinates state allocation naming
  have owners : ∀ a,frame.owner a=naming.val a := by
    intro a
    exact marked_tower_physical_quotient_naming_ENTIRE_owner
      (markedTowerPhysicalAllocatedLevelFrame state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation)
      ((markedTowerAllocatedActualChildNameFiberLabels state allocation).forward naming).val a
  refine ⟨owners,fun a => (coords.owner a).trans (owners a),?_,?_⟩
  · intro a q
    exact Iff.of_eq (congrArg (target.relation a) (coords.entry q))
  · intro q
    exact ⟨rfl,congrArg some (Subtype.ext (coords.entry q).symm)⟩

end ActualGraphChildNames

section WholeActualImageNameFiberTransport
variable (first second : MarkedStrongState.{u})
variable (firstAllocation : MarkedTowerPhysicalLabelAllocation first.vertices (markedTowerOriginalPhysicalLevelFrame first) first.marks)
variable (secondAllocation : MarkedTowerPhysicalLabelAllocation second.vertices (markedTowerOriginalPhysicalLevelFrame second) second.marks)
variable (image : GraphIso (markedTowerCanonicalAllocatedState first firstAllocation).relation
  (markedTowerCanonicalAllocatedState second secondAllocation).relation)
variable (roots : image.forward (markedTowerCanonicalAllocatedState first firstAllocation).header=
  (markedTowerCanonicalAllocatedState second secondAllocation).header)

noncomputable def markedTowerAllocatedActualImageChildNameFiberTransport :
    LabelIso (MarkedTowerAllocatedActualChildNameFiber first firstAllocation)
      (MarkedTowerAllocatedActualChildNameFiber second secondAllocation) := by
  let relative := markedTowerAllocatedImageRelativeLabels first second firstAllocation secondAllocation image roots
  let coords := markedTowerAllocatedImageRelativeFrameCoordinates first second firstAllocation secondAllocation image roots
  let actual := markedTowerActualRootedFrameCoordinates _ _ image roots
  have partition : ∀ a b,
      markedLevelLabel (markedTowerCanonicalAllocatedState first firstAllocation) a=
        markedLevelLabel (markedTowerCanonicalAllocatedState first firstAllocation) b ↔
      markedLevelLabel (markedTowerCanonicalAllocatedState second secondAllocation) (image.forward a)=
        markedLevelLabel (markedTowerCanonicalAllocatedState second secondAllocation) (image.forward b) := by
    intro a b
    exact ⟨fun same => (actual.owner a).symm.trans ((congrArg actual.quotient.forward same).trans (actual.owner b)),
      fun same => label_iso_injective actual.quotient ((actual.owner a).trans (same.trans (actual.owner b).symm))⟩
  have backPartition : ∀ a b,
      markedLevelLabel (markedTowerCanonicalAllocatedState first firstAllocation) (image.backward a)=
        markedLevelLabel (markedTowerCanonicalAllocatedState first firstAllocation) (image.backward b) ↔
      markedLevelLabel (markedTowerCanonicalAllocatedState second secondAllocation) a=
        markedLevelLabel (markedTowerCanonicalAllocatedState second secondAllocation) b := by
    intro a b
    have moved := partition (image.backward a) (image.backward b)
    simpa only [image.right_inverse] using moved
  have backEntry : ∀ r,image.backward (secondAllocation.entry r)=firstAllocation.entry (relative.backward r) := by
    intro r
    have entry := marked_tower_allocated_image_ENTIRE_relative_entries first second firstAllocation secondAllocation image roots (relative.backward r)
    change secondAllocation.entry (relative.forward (relative.backward r))=image.forward (firstAllocation.entry (relative.backward r)) at entry
    exact (congrArg image.backward (congrArg secondAllocation.entry (relative.right_inverse r))).symm.trans
      ((congrArg image.backward entry).trans (image.left_inverse _))
  have backRoot : image.backward (markedTowerCanonicalAllocatedState second secondAllocation).header=
      (markedTowerCanonicalAllocatedState first firstAllocation).header :=
    (congrArg image.backward roots).symm.trans (image.left_inverse _)
  refine {
    forward := fun naming => ⟨fun a => relative.forward (naming.val (image.backward a)),?_⟩
    backward := fun naming => ⟨fun a => relative.backward (naming.val (image.forward a)),?_⟩
    left_inverse := ?_
    right_inverse := ?_ }
  · refine ⟨?_,?_,?_,?_⟩
    · exact (congrArg relative.forward ((congrArg naming.val backRoot).trans naming.property.1)).trans coords.root
    · intro a b
      exact (Iff.intro (label_iso_injective relative) (congrArg relative.forward)).trans
        ((naming.property.2.1 _ _).trans (backPartition a b))
    · intro r
      obtain ⟨a,owner⟩ := naming.property.2.2.1 (relative.backward r)
      exact ⟨image.forward a,(congrArg relative.forward
        ((congrArg naming.val (image.left_inverse a)).trans owner)).trans (relative.right_inverse r)⟩
    · intro r own
      have oldOwn : ¬ markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame first) (relative.backward r) := by
        intro child
        have moved := (marked_tower_allocated_image_ENTIRE_relative_child_slots first second firstAllocation secondAllocation image roots _).mp child
        exact own ((Iff.of_eq (congrArg (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame second))
          (relative.right_inverse r))).mp moved)
      exact (congrArg relative.forward ((congrArg naming.val (backEntry r)).trans
        (naming.property.2.2.2 _ oldOwn))).trans (relative.right_inverse r)
  · refine ⟨?_,?_,?_,?_⟩
    · exact (congrArg relative.backward ((congrArg naming.val roots).trans naming.property.1)).trans
        ((congrArg relative.backward coords.root).symm.trans (relative.left_inverse _))
    · intro a b
      exact (Iff.intro (label_iso_injective relative.symm) (congrArg relative.backward)).trans
        ((naming.property.2.1 _ _).trans (partition a b).symm)
    · intro q
      obtain ⟨a,owner⟩ := naming.property.2.2.1 (relative.forward q)
      exact ⟨image.backward a,(congrArg relative.backward
        ((congrArg naming.val (image.right_inverse a)).trans owner)).trans (relative.left_inverse q)⟩
    · intro q own
      have newOwn : ¬ markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame second) (relative.forward q) :=
        fun child => own ((marked_tower_allocated_image_ENTIRE_relative_child_slots first second firstAllocation secondAllocation image roots q).mpr child)
      exact (congrArg relative.backward ((congrArg naming.val
        (marked_tower_allocated_image_ENTIRE_relative_entries first second firstAllocation secondAllocation image roots q).symm).trans
        (naming.property.2.2.2 _ newOwn))).trans (relative.left_inverse q)
  · intro naming
    apply Subtype.ext
    funext a
    change relative.backward (relative.forward (naming.val (image.backward (image.forward a))))=naming.val a
    exact (relative.left_inverse _).trans (congrArg naming.val (image.left_inverse a))
  · intro naming
    apply Subtype.ext
    funext a
    change relative.forward (relative.backward (naming.val (image.forward (image.backward a))))=naming.val a
    exact (relative.right_inverse _).trans (congrArg naming.val (image.right_inverse a))

include image roots in
theorem marked_tower_allocated_actual_image_ENTIRE_child_name_fiber_transport_count :
    finiteCardinality ⟨markedTowerAllocatedActualChildNameFiberListing first firstAllocation⟩=
      finiteCardinality ⟨markedTowerAllocatedActualChildNameFiberListing second secondAllocation⟩ := by
  let labels := markedTowerAllocatedActualImageChildNameFiberTransport first second firstAllocation secondAllocation image roots
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end WholeActualImageNameFiberTransport

section WholeGraftSameImage
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (loopless : Loopless (OriginalTowerReturnNode.returnState state
  (markedTowerOriginalAncestorNode state d ancestor positive)).relation)
variable (firstMandatory secondMandatory : Nat)
variable (firstGraph : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless firstMandatory)
variable (secondGraph : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless secondMandatory)
variable (firstAllocation : MarkedTowerPhysicalLabelAllocation
  (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless firstMandatory firstGraph).vertices
  (markedTowerOriginalPhysicalLevelFrame (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless firstMandatory firstGraph))
  (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless firstMandatory firstGraph).marks)
variable (secondAllocation : MarkedTowerPhysicalLabelAllocation
  (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless secondMandatory secondGraph).vertices
  (markedTowerOriginalPhysicalLevelFrame (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless secondMandatory secondGraph))
  (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless secondMandatory secondGraph).marks)
variable (sameImage : ∀ a b : state.carrier,
  (markedTowerCanonicalAllocatedState
    (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless firstMandatory firstGraph) firstAllocation).relation a b ↔
  (markedTowerCanonicalAllocatedState
    (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless secondMandatory secondGraph) secondAllocation).relation a b)

noncomputable def markedTowerWholeHistogramAllocatedSameImageIso :
    GraphIso
      (markedTowerCanonicalAllocatedState
        (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless firstMandatory firstGraph) firstAllocation).relation
      (markedTowerCanonicalAllocatedState
        (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless secondMandatory secondGraph) secondAllocation).relation where
  forward := id
  backward := id
  left_inverse _ := rfl
  right_inverse _ := rfl
  edge_iff := sameImage

theorem marked_tower_whole_histogram_ENTIRE_same_image_header :
    (markedTowerWholeHistogramAllocatedSameImageIso state d ancestor positive loopless firstMandatory secondMandatory
      firstGraph secondGraph firstAllocation secondAllocation sameImage).forward
      (markedTowerCanonicalAllocatedState
        (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless firstMandatory firstGraph) firstAllocation).header=
    (markedTowerCanonicalAllocatedState
      (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless secondMandatory secondGraph) secondAllocation).header := by
  have firstPins := marked_tower_whole_histogram_ENTIRE_canonical_allocated_graft_recovery state d ancestor positive loopless firstMandatory firstGraph firstAllocation
  have secondPins := marked_tower_whole_histogram_ENTIRE_canonical_allocated_graft_recovery state d ancestor positive loopless secondMandatory secondGraph secondAllocation
  exact firstPins.2.2.1.trans secondPins.2.2.1.symm

noncomputable def markedTowerWholeHistogramAllocatedSameImageNameFiberLabels :=
  markedTowerAllocatedActualImageChildNameFiberTransport
    (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless firstMandatory firstGraph)
    (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless secondMandatory secondGraph)
    firstAllocation secondAllocation
    (markedTowerWholeHistogramAllocatedSameImageIso state d ancestor positive loopless firstMandatory secondMandatory
      firstGraph secondGraph firstAllocation secondAllocation sameImage)
    (marked_tower_whole_histogram_ENTIRE_same_image_header state d ancestor positive loopless firstMandatory secondMandatory
      firstGraph secondGraph firstAllocation secondAllocation sameImage)

include sameImage in
theorem marked_tower_whole_histogram_ENTIRE_same_image_name_fiber_count :
    finiteCardinality ⟨markedTowerAllocatedActualChildNameFiberListing
      (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless firstMandatory firstGraph) firstAllocation⟩=
    finiteCardinality ⟨markedTowerAllocatedActualChildNameFiberListing
      (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless secondMandatory secondGraph) secondAllocation⟩ := by
  let labels := markedTowerWholeHistogramAllocatedSameImageNameFiberLabels state d ancestor positive loopless firstMandatory secondMandatory
    firstGraph secondGraph firstAllocation secondAllocation sameImage
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end WholeGraftSameImage


/-! Complete independently supplied recursive decorations over a fixed actual image.
Only quotient presentations are identified; top physical owner names remain visible. -/
noncomputable def markedTowerPhysicalIndependentActualFrameCoordinates
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (frame : MarkedTowerPhysicalLevelFrame state.carrier)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (body : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children))
    (pins : markedTowerPhysicalTreePins (.node frame sources children) state.header state.marks)
    (graph : markedTowerPhysicalTreeRelation (.node frame sources children)=state.relation) :
    MarkedTowerPhysicalFrameCoordinates ⟨id,id,fun _ => rfl,fun _ => rfl⟩
      frame (markedTowerOriginalPhysicalLevelFrame state) := by
  let data := markedTowerPhysicalTreeInflationData state.vertices frame sources children body
  have same : singleEntryInflationRelation data=state.relation :=
    (marked_tower_physical_tree_ENTIRE_independent_inflation state.vertices frame sources children body).trans graph
  let coords := markedTowerIndependentCanonicalLevelIso state loopless frame.entryIn frame.root data
    frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1 same
  refine ⟨coords,?_,?_,?_⟩
  · exact congrArg (markedLevelLabel state) pins.1
  · exact marked_tower_independent_ALL_canonical_quotient_coordinates state loopless frame.entryIn frame.root data
      frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1 same
  · exact marked_tower_independent_ALL_canonical_entry_coordinates state loopless frame.entryIn frame.root data
      frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1 same

structure MarkedTowerAllocatedIndependentTreeDecoration
    (state : MarkedStrongState.{u})
    (allocation : MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks) where
  frame : MarkedTowerPhysicalLevelFrame state.carrier
  sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
    {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a}
  children : ∀ q,MarkedTowerPhysicalCellFat frame q →
    MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q))
  names : LabelIso frame.quotient (MarkedLevelVertex state)
  root : names.forward frame.root=markedLevelLabel state state.header
  ownLevel : ∀ q,¬ markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) q →
    names.forward (frame.owner (allocation.entry q))=q
  body : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children)
  faithful : MarkedTowerPhysicalTreeFaithfulReturns (.node frame sources children)
  pins : markedTowerPhysicalTreePins (.node frame sources children)
    (markedTowerCanonicalAllocatedState state allocation).header (markedTowerCanonicalAllocatedState state allocation).marks
  graph : markedTowerPhysicalTreeRelation (.node frame sources children)=
    (markedTowerCanonicalAllocatedState state allocation).relation

section WholeDecoratedNameFiber
variable (state : MarkedStrongState.{u})
variable (allocation : MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks)

noncomputable def markedTowerAllocatedIndependentDecorationCode
    (decoration : MarkedTowerAllocatedIndependentTreeDecoration state allocation) :
    MarkedTowerPhysicalTreeCode state.carrier :=
  .node decoration.frame decoration.sources decoration.children

theorem markedTowerCanonicalAllocatedLoopless (loopless : Loopless state.relation) :
    Loopless (markedTowerCanonicalAllocatedState state allocation).relation := by
  intro a edge
  exact loopless _ edge

noncomputable def markedTowerAllocatedIndependentDecorationNames
    (loopless : Loopless state.relation)
    (decoration : MarkedTowerAllocatedIndependentTreeDecoration state allocation) :
    MarkedTowerAllocatedActualChildNameFiber state allocation := by
  let target := markedTowerCanonicalAllocatedState state allocation
  let coords := markedTowerPhysicalIndependentActualFrameCoordinates target
    (markedTowerCanonicalAllocatedLoopless state allocation loopless)
    decoration.frame decoration.sources decoration.children decoration.body decoration.pins decoration.graph
  refine ⟨fun a => decoration.names.forward (decoration.frame.owner a),?_,?_,?_,decoration.ownLevel⟩
  · have owner := congrArg decoration.frame.owner decoration.pins.1
    exact (congrArg decoration.names.forward ((decoration.frame.entryIn _).symm.trans owner)).symm.trans decoration.root
  · intro a b
    constructor
    · intro same
      exact (coords.owner a).symm.trans
        ((congrArg coords.quotient.forward (label_iso_injective decoration.names same)).trans (coords.owner b))
    · intro same
      exact congrArg decoration.names.forward (label_iso_injective coords.quotient
        ((coords.owner a).trans (same.trans (coords.owner b).symm)))
  · intro q
    exact ⟨decoration.frame.entry (decoration.names.backward q),
      (congrArg decoration.names.forward (decoration.frame.entryIn _)).trans (decoration.names.right_inverse q)⟩

theorem marked_tower_allocated_actual_ENTIRE_independent_decoration_exists
    (loopless : Loopless state.relation) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (naming : MarkedTowerAllocatedActualChildNameFiber state allocation) :
    ∃ decoration : MarkedTowerAllocatedIndependentTreeDecoration state allocation,
      ∀ a,decoration.names.forward (decoration.frame.owner a)=naming.val a := by
  let target := markedTowerCanonicalAllocatedState state allocation
  have targetAccepted : target.AllMarksValid ∧ CoreSelfcoreShape target :=
    ⟨(marked_tower_canonical_allocation_ENTIRE_joint_core_header_marks state allocation accepted).1,
      (marked_tower_canonical_allocation_ENTIRE_joint_core_header_marks state allocation accepted).2.1⟩
  let targetLoopless := markedTowerCanonicalAllocatedLoopless state allocation loopless
  obtain ⟨frame,sources,children,body,graph,pins,faithful,_,_⟩ :=
    marked_ENTIRE_original_joint_core_ADMISSIBLE_independent_level_recovery target targetLoopless targetAccepted
  let canonical := markedTowerPhysicalIndependentActualFrameCoordinates target targetLoopless frame sources children body pins graph
  let named := markedTowerAllocatedActualNamedFrameCoordinates state allocation naming
  let names := canonical.quotient.trans named.quotient
  have owner : ∀ a,names.forward (frame.owner a)=naming.val a := by
    intro a
    exact (congrArg named.quotient.forward (canonical.owner a)).trans
      ((marked_tower_allocated_actual_ENTIRE_named_graph_recovery state allocation naming).2.1 a)
  have root : names.forward frame.root=markedLevelLabel state state.header :=
    (congrArg names.forward (frame.entryIn frame.root).symm).trans
      ((owner (frame.entry frame.root)).trans ((congrArg naming.val pins.1).trans naming.property.1))
  have own : ∀ q,¬ markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) q →
      names.forward (frame.owner (allocation.entry q))=q :=
    fun q own => (owner (allocation.entry q)).trans (naming.property.2.2.2 q own)
  exact ⟨⟨frame,sources,children,names,root,own,body,faithful,pins,graph⟩,owner⟩

noncomputable def markedTowerAllocatedActualNameToIndependentDecoration
    (loopless : Loopless state.relation) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (naming : MarkedTowerAllocatedActualChildNameFiber state allocation) :
    MarkedTowerAllocatedIndependentTreeDecoration state allocation :=
  Classical.choose (marked_tower_allocated_actual_ENTIRE_independent_decoration_exists state allocation loopless accepted naming)

theorem marked_tower_allocated_actual_ENTIRE_independent_decoration_name_inverse
    (loopless : Loopless state.relation) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (naming : MarkedTowerAllocatedActualChildNameFiber state allocation) :
    markedTowerAllocatedIndependentDecorationNames state allocation loopless
      (markedTowerAllocatedActualNameToIndependentDecoration state allocation loopless accepted naming)=naming := by
  apply Subtype.ext
  funext a
  exact Classical.choose_spec (marked_tower_allocated_actual_ENTIRE_independent_decoration_exists state allocation loopless accepted naming) a

theorem marked_tower_allocated_actual_ENTIRE_independent_decorations_recursive_coordinates
    (first second : MarkedTowerAllocatedIndependentTreeDecoration state allocation) :
    MarkedTowerPhysicalTreeCodeCoordinates
      (markedTowerAllocatedIndependentDecorationCode state allocation first)
      (markedTowerAllocatedIndependentDecorationCode state allocation second)
      ⟨id,id,fun _ => rfl,fun _ => rfl⟩ := by
  let target := markedTowerCanonicalAllocatedState state allocation
  apply marked_tower_physical_ENTIRE_recursive_code_unique target.vertices target.vertices
    (.node first.frame first.sources first.children) (.node second.frame second.sources second.children)
    ⟨id,id,fun _ => rfl,fun _ => rfl⟩ target.header target.header target.marks target.marks
    first.body second.body first.faithful second.faithful first.pins second.pins rfl
  intro a b
  exact Iff.of_eq (congrFun (congrFun (first.graph.trans second.graph.symm) a) b)

noncomputable def MarkedTowerAllocatedIndependentDecorationCoordinates
    (first second : MarkedTowerAllocatedIndependentTreeDecoration state allocation) : Prop :=
  MarkedTowerPhysicalTreeCodeCoordinates
    (markedTowerAllocatedIndependentDecorationCode state allocation first)
    (markedTowerAllocatedIndependentDecorationCode state allocation second)
    ⟨id,id,fun _ => rfl,fun _ => rfl⟩ ∧
  ∀ a,first.names.forward (first.frame.owner a)=second.names.forward (second.frame.owner a)

theorem marked_tower_allocated_actual_ENTIRE_decoration_coordinates_iff_names
    (loopless : Loopless state.relation)
    (first second : MarkedTowerAllocatedIndependentTreeDecoration state allocation) :
    MarkedTowerAllocatedIndependentDecorationCoordinates state allocation first second ↔
      markedTowerAllocatedIndependentDecorationNames state allocation loopless first=
        markedTowerAllocatedIndependentDecorationNames state allocation loopless second := by
  constructor
  · intro coords
    exact Subtype.ext (funext coords.2)
  · intro same
    exact ⟨marked_tower_allocated_actual_ENTIRE_independent_decorations_recursive_coordinates state allocation first second,
      fun a => congrFun (congrArg Subtype.val same) a⟩

theorem marked_tower_allocated_actual_ENTIRE_named_recursive_recovery
    (first second : MarkedTowerAllocatedIndependentTreeDecoration state allocation)
    (coordinates : MarkedTowerAllocatedIndependentDecorationCoordinates state allocation first second) :
    ∃ coords : MarkedTowerPhysicalFrameCoordinates ⟨id,id,fun _ => rfl,fun _ => rfl⟩ first.frame second.frame,
    ∃ shots : (∀ a b,(markedTowerPhysicalTreeLevelData (.node first.frame first.sources first.children)).shots a b ↔
      (markedTowerPhysicalTreeLevelData (.node second.frame second.sources second.children)).shots a b),
      (∀ q,second.names.forward (coords.quotient.forward q)=first.names.forward q) ∧
      (∀ q r,first.frame.outer.val q r ↔ second.frame.outer.val (coords.quotient.forward q) (coords.quotient.forward r)) ∧
      (∀ arc : SelfcoreTowerArc first.frame.outer.val,∀ a : SelfcoreTowerCell first.frame.owner arc.val.1,
        (first.sources arc).val a ↔
          (second.sources (markedTowerPhysicalMatchedArc first.frame first.sources first.children
            second.frame second.sources second.children coords shots arc)).val
            ((markedTowerPhysicalMatchedCellLabels coords arc.val.1).forward a)) ∧
      (∀ q fat,∃ otherFat : MarkedTowerPhysicalCellFat second.frame (coords.quotient.forward q),
        MarkedTowerPhysicalTreeCodeCoordinates (first.children q fat)
          (second.children (coords.quotient.forward q) otherFat)
          (protectedOptionLabels (markedTowerPhysicalMatchedCellLabels coords q))) := by
  obtain ⟨coords,internal,shots,nested⟩ := coordinates.1
  refine ⟨coords,shots,?_,?_,?_,nested⟩
  · intro q
    have owner := coords.owner (first.frame.entry q)
    change coords.quotient.forward (first.frame.owner (first.frame.entry q))=
      second.frame.owner (first.frame.entry q) at owner
    exact (congrArg second.names.forward ((congrArg coords.quotient.forward (first.frame.entryIn q)).symm.trans owner)).trans
      ((coordinates.2 (first.frame.entry q)).symm.trans (congrArg first.names.forward (first.frame.entryIn q)))
  · exact marked_tower_physical_matched_ALL_outer_arcs first.frame first.sources first.children
      second.frame second.sources second.children coords shots
  · exact marked_tower_physical_matched_ALL_literal_source_subsets first.frame first.sources first.children
      second.frame second.sources second.children coords shots

noncomputable def markedTowerAllocatedIndependentDecorationSetoid :
    Setoid (MarkedTowerAllocatedIndependentTreeDecoration state allocation) where
  r := MarkedTowerAllocatedIndependentDecorationCoordinates state allocation
  iseqv := {
    refl := fun first => ⟨marked_tower_allocated_actual_ENTIRE_independent_decorations_recursive_coordinates state allocation first first,
      fun _ => rfl⟩
    symm := fun {first _second} coords =>
      ⟨marked_tower_allocated_actual_ENTIRE_independent_decorations_recursive_coordinates state allocation _second first,
        fun a => (coords.2 a).symm⟩
    trans := fun {first _second third} left right =>
      ⟨marked_tower_allocated_actual_ENTIRE_independent_decorations_recursive_coordinates state allocation first third,
        fun a => (left.2 a).trans (right.2 a)⟩ }

noncomputable def MarkedTowerAllocatedIndependentDecorationFiber :=
  Quotient (markedTowerAllocatedIndependentDecorationSetoid state allocation)

noncomputable def markedTowerAllocatedIndependentDecorationFiberLabels
    (loopless : Loopless state.relation) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    LabelIso (MarkedTowerAllocatedIndependentDecorationFiber state allocation)
      (MarkedTowerAllocatedActualChildNameFiber state allocation) where
  forward := Quotient.lift (markedTowerAllocatedIndependentDecorationNames state allocation loopless)
    (fun first second coords =>
      (marked_tower_allocated_actual_ENTIRE_decoration_coordinates_iff_names state allocation loopless first second).mp coords)
  backward := fun naming => Quotient.mk (markedTowerAllocatedIndependentDecorationSetoid state allocation)
    (markedTowerAllocatedActualNameToIndependentDecoration state allocation loopless accepted naming)
  left_inverse := by
    intro value
    refine Quotient.inductionOn value (fun decoration => ?_)
    apply Quotient.sound
    apply (marked_tower_allocated_actual_ENTIRE_decoration_coordinates_iff_names state allocation loopless _ decoration).mpr
    exact marked_tower_allocated_actual_ENTIRE_independent_decoration_name_inverse state allocation loopless accepted _
  right_inverse := fun naming =>
    marked_tower_allocated_actual_ENTIRE_independent_decoration_name_inverse state allocation loopless accepted naming

noncomputable def markedTowerAllocatedIndependentDecorationFiberListing
    (loopless : Loopless state.relation) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    FiniteListing (MarkedTowerAllocatedIndependentDecorationFiber state allocation) :=
  selfcoreOrderedListingRelabel (markedTowerAllocatedActualChildNameFiberListing state allocation)
    (markedTowerAllocatedIndependentDecorationFiberLabels state allocation loopless accepted).symm

theorem marked_tower_allocated_actual_ENTIRE_recursive_decoration_fiber_J_factorial
    (loopless : Loopless state.relation) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    finiteCardinality ⟨markedTowerAllocatedIndependentDecorationFiberListing state allocation loopless accepted⟩=
      Factorial (selectionSize (markedTowerOriginalPhysicalLevelFrame state).vertices.elements
        (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state))) := by
  let labels := markedTowerAllocatedIndependentDecorationFiberLabels state allocation loopless accepted
  exact (cardinality_bijection ⟨markedTowerAllocatedIndependentDecorationFiberListing state allocation loopless accepted⟩
    ⟨markedTowerAllocatedActualChildNameFiberListing state allocation⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (marked_tower_allocated_actual_ENTIRE_child_name_fiber_J_factorial state allocation)

theorem marked_tower_allocated_actual_ENTIRE_independent_decoration_recursive_core
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (decoration : MarkedTowerAllocatedIndependentTreeDecoration state allocation) :
    MarkedTowerPhysicalTreeCoreAdmissible (markedTowerAllocatedIndependentDecorationCode state allocation decoration)
      (markedTowerCanonicalAllocatedState state allocation).header (markedTowerCanonicalAllocatedState state allocation).marks := by
  let target := markedTowerCanonicalAllocatedState state allocation
  apply marked_tower_physical_tree_ENTIRE_original_recursive_core_admissibility target.vertices _ target.header target.marks
    decoration.body decoration.faithful decoration.pins
  change TowerPhysicalJointCore (markedTowerPhysicalTreeRelation (.node decoration.frame decoration.sources decoration.children)) target.header target.marks
  rw [decoration.graph]
  exact ⟨(marked_tower_canonical_allocation_ENTIRE_joint_core_header_marks state allocation accepted).1,
    (marked_tower_canonical_allocation_ENTIRE_joint_core_header_marks state allocation accepted).2.1⟩

theorem marked_tower_allocated_actual_ENTIRE_independent_decoration_native_levels
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (decoration : MarkedTowerAllocatedIndependentTreeDecoration state allocation) :
    MarkedTowerPhysicalTreeNativeLevels (markedTowerAllocatedIndependentDecorationCode state allocation decoration)
      (markedTowerCanonicalAllocatedState state allocation).marks none := by
  let target := markedTowerCanonicalAllocatedState state allocation
  have joint : TowerPhysicalJointCore (markedTowerPhysicalTreeRelation (markedTowerAllocatedIndependentDecorationCode state allocation decoration)) target.header target.marks := by
    change TowerPhysicalJointCore (markedTowerPhysicalTreeRelation (.node decoration.frame decoration.sources decoration.children)) target.header target.marks
    rw [decoration.graph]
    exact ⟨(marked_tower_canonical_allocation_ENTIRE_joint_core_header_marks state allocation accepted).1,
      (marked_tower_canonical_allocation_ENTIRE_joint_core_header_marks state allocation accepted).2.1⟩
  have conditions := (marked_tower_physical_ENTIRE_joint_core_iff_local_conditions target.vertices
    (markedTowerAllocatedIndependentDecorationCode state allocation decoration) target.header target.marks
    decoration.body decoration.faithful decoration.pins).mp joint
  exact (marked_tower_physical_ENTIRE_local_grammar_iff_actual_native_levels target.vertices
    (markedTowerAllocatedIndependentDecorationCode state allocation decoration) target.header target.marks
    decoration.body decoration.faithful decoration.pins conditions.2).mp conditions.1

end WholeDecoratedNameFiber
section IndependentDecorationImageTransport
variable (first second : MarkedStrongState.{u})
variable (firstAllocation : MarkedTowerPhysicalLabelAllocation first.vertices (markedTowerOriginalPhysicalLevelFrame first) first.marks)
variable (secondAllocation : MarkedTowerPhysicalLabelAllocation second.vertices (markedTowerOriginalPhysicalLevelFrame second) second.marks)
variable (firstLoopless : Loopless first.relation) (secondLoopless : Loopless second.relation)
variable (firstAccepted : first.AllMarksValid ∧ CoreSelfcoreShape first)
variable (secondAccepted : second.AllMarksValid ∧ CoreSelfcoreShape second)
variable (image : GraphIso (markedTowerCanonicalAllocatedState first firstAllocation).relation
  (markedTowerCanonicalAllocatedState second secondAllocation).relation)
variable (roots : image.forward (markedTowerCanonicalAllocatedState first firstAllocation).header=
  (markedTowerCanonicalAllocatedState second secondAllocation).header)

noncomputable def markedTowerAllocatedIndependentDecorationImageFiberLabels :
    LabelIso (MarkedTowerAllocatedIndependentDecorationFiber first firstAllocation)
      (MarkedTowerAllocatedIndependentDecorationFiber second secondAllocation) :=
  ((markedTowerAllocatedIndependentDecorationFiberLabels first firstAllocation firstLoopless firstAccepted).trans
    (markedTowerAllocatedActualImageChildNameFiberTransport first second firstAllocation secondAllocation image roots)).trans
    (markedTowerAllocatedIndependentDecorationFiberLabels second secondAllocation secondLoopless secondAccepted).symm

include image roots in
theorem marked_tower_allocated_actual_image_ENTIRE_independent_recursive_coordinates
    (left : MarkedTowerAllocatedIndependentTreeDecoration first firstAllocation)
    (right : MarkedTowerAllocatedIndependentTreeDecoration second secondAllocation) :
    MarkedTowerPhysicalTreeCodeCoordinates
      (markedTowerAllocatedIndependentDecorationCode first firstAllocation left)
      (markedTowerAllocatedIndependentDecorationCode second secondAllocation right)
      ⟨image.forward,image.backward,image.left_inverse,image.right_inverse⟩ := by
  let source := markedTowerCanonicalAllocatedState first firstAllocation
  let target := markedTowerCanonicalAllocatedState second secondAllocation
  apply marked_tower_physical_ENTIRE_recursive_code_unique source.vertices target.vertices
    (.node left.frame left.sources left.children) (.node right.frame right.sources right.children)
    ⟨image.forward,image.backward,image.left_inverse,image.right_inverse⟩ source.header target.header source.marks target.marks
    left.body right.body left.faithful right.faithful left.pins right.pins roots
  intro a b
  exact (Iff.of_eq (congrFun (congrFun left.graph a) b)).trans
    ((image.edge_iff a b).trans (Iff.of_eq (congrFun (congrFun right.graph (image.forward a)) (image.forward b))).symm)

include image roots in
theorem marked_tower_allocated_actual_image_ENTIRE_recursive_decoration_fiber_transport_count :
    finiteCardinality ⟨markedTowerAllocatedIndependentDecorationFiberListing first firstAllocation firstLoopless firstAccepted⟩=
      finiteCardinality ⟨markedTowerAllocatedIndependentDecorationFiberListing second secondAllocation secondLoopless secondAccepted⟩ := by
  let labels := markedTowerAllocatedIndependentDecorationImageFiberLabels first second firstAllocation secondAllocation
    firstLoopless secondLoopless firstAccepted secondAccepted image roots
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end IndependentDecorationImageTransport

section WholeHistogramDecoratedAllocationCensus
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (loopless : Loopless (OriginalTowerReturnNode.returnState state
  (markedTowerOriginalAncestorNode state d ancestor positive)).relation)
variable (originalLoopless : Loopless state.relation)
variable (originalMarks : state.AllMarksValid) (originalCore : CoreSelfcoreShape state)
variable (mandatory : Nat)

include originalLoopless in
theorem markedTowerWholeHistogramCanonicalSourceLoopless
    (E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory) :
    Loopless (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E).relation :=
  marked_tower_graft_ENTIRE_loopless state (markedTowerOriginalAncestorNode state d ancestor positive)
    loopless originalLoopless (markedTowerPhysicalGraftExtract state _ loopless E.val.val)

noncomputable def markedTowerWholeHistogramIndependentDecorationAllocationListing
    (E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory) :=
  let source := markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E
  sigmaListing (markedTowerPhysicalLabelAllocationListing source.vertices (markedTowerOriginalPhysicalLevelFrame source) source.marks)
    (fun allocation => markedTowerAllocatedIndependentDecorationFiberListing source allocation
      (markedTowerWholeHistogramCanonicalSourceLoopless state d ancestor positive loopless originalLoopless mandatory E)
      E.val.property)

noncomputable def markedTowerWholeHistogramIndependentDecoratedCensusListing :=
  sigmaListing (markedTowerWholeActualHistogramFiberListing state d ancestor positive loopless originalMarks originalCore mandatory)
    (markedTowerWholeHistogramIndependentDecorationAllocationListing state d ancestor positive loopless originalLoopless mandatory)

theorem marked_tower_whole_histogram_ENTIRE_recursive_decoration_allocation_fiber_count
    (E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory) :
    let source := markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E
    finiteCardinality ⟨markedTowerWholeHistogramIndependentDecorationAllocationListing state d ancestor positive loopless originalLoopless mandatory E⟩=
      finiteCardinality ⟨markedTowerPhysicalLabelAllocationListing source.vertices (markedTowerOriginalPhysicalLevelFrame source) source.marks⟩ *
        Factorial (selectionSize (markedTowerOriginalPhysicalLevelFrame source).vertices.elements
          (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame source))) := by
  dsimp only
  let source := markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E
  let allocations := markedTowerPhysicalLabelAllocationListing source.vertices (markedTowerOriginalPhysicalLevelFrame source) source.marks
  have count := cardinality_sigma allocations
    (fun allocation => ⟨markedTowerAllocatedIndependentDecorationFiberListing source allocation
      (markedTowerWholeHistogramCanonicalSourceLoopless state d ancestor positive loopless originalLoopless mandatory E) E.val.property⟩)
    ⟨markedTowerWholeHistogramIndependentDecorationAllocationListing state d ancestor positive loopless originalLoopless mandatory E⟩
  let childCount := Factorial (selectionSize (markedTowerOriginalPhysicalLevelFrame source).vertices.elements
    (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame source)))
  have functions : (fun allocation => finiteCardinality ⟨markedTowerAllocatedIndependentDecorationFiberListing source allocation
      (markedTowerWholeHistogramCanonicalSourceLoopless state d ancestor positive loopless originalLoopless mandatory E) E.val.property⟩)=
      (fun _ : MarkedTowerPhysicalLabelAllocation source.vertices (markedTowerOriginalPhysicalLevelFrame source) source.marks => childCount) := by
    funext allocation
    exact marked_tower_allocated_actual_ENTIRE_recursive_decoration_fiber_J_factorial source allocation
      (markedTowerWholeHistogramCanonicalSourceLoopless state d ancestor positive loopless originalLoopless mandatory E) E.val.property
  have constant := congrArg (fun f => (allocations.elements.map f).sum) functions
  exact count.trans (constant.trans ((sum_map_constant allocations.elements childCount).trans
    (congrArg (fun n => n*childCount) (cardinality_from_listing ⟨allocations⟩ allocations).symm)))

theorem marked_tower_whole_histogram_ENTIRE_varying_recursive_decoration_allocation_census :
    finiteCardinality ⟨markedTowerWholeHistogramIndependentDecoratedCensusListing state d ancestor positive loopless
      originalLoopless originalMarks originalCore mandatory⟩=
    ((markedTowerWholeActualHistogramFiberListing state d ancestor positive loopless originalMarks originalCore mandatory).elements.map
      (fun E =>
        let source := markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E
        finiteCardinality ⟨markedTowerPhysicalLabelAllocationListing source.vertices (markedTowerOriginalPhysicalLevelFrame source) source.marks⟩ *
          Factorial (selectionSize (markedTowerOriginalPhysicalLevelFrame source).vertices.elements
            (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame source))))).sum := by
  have count := cardinality_sigma
    (markedTowerWholeActualHistogramFiberListing state d ancestor positive loopless originalMarks originalCore mandatory)
    (fun E => ⟨markedTowerWholeHistogramIndependentDecorationAllocationListing state d ancestor positive loopless originalLoopless mandatory E⟩)
    ⟨markedTowerWholeHistogramIndependentDecoratedCensusListing state d ancestor positive loopless originalLoopless originalMarks originalCore mandatory⟩
  have functions : (fun E => finiteCardinality ⟨markedTowerWholeHistogramIndependentDecorationAllocationListing
      state d ancestor positive loopless originalLoopless mandatory E⟩)=
      (fun E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory =>
        let source := markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E
        finiteCardinality ⟨markedTowerPhysicalLabelAllocationListing source.vertices (markedTowerOriginalPhysicalLevelFrame source) source.marks⟩ *
          Factorial (selectionSize (markedTowerOriginalPhysicalLevelFrame source).vertices.elements
            (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame source)))) := by
    funext E
    exact marked_tower_whole_histogram_ENTIRE_recursive_decoration_allocation_fiber_count
      state d ancestor positive loopless originalLoopless mandatory E
  exact count.trans (congrArg (fun f =>
    ((markedTowerWholeActualHistogramFiberListing state d ancestor positive loopless originalMarks originalCore mandatory).elements.map f).sum) functions)

theorem marked_tower_whole_histogram_ENTIRE_varying_recursive_decorated_multinomial_census :
    finiteCardinality ⟨markedTowerWholeHistogramIndependentDecoratedCensusListing state d ancestor positive loopless
      originalLoopless originalMarks originalCore mandatory⟩=
    ((markedTowerWholeActualHistogramFiberListing state d ancestor positive loopless originalMarks originalCore mandatory).elements.map
      (fun E =>
        let source := markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E
        let frame := markedTowerOriginalPhysicalLevelFrame source
        ((boolListing.elements.map (fun color =>
          Factorial (markedTowerPhysicalLabelPool source.vertices frame source.marks color).elements.length /
            (frame.vertices.elements.map (fun q => Factorial
              (tagFiberListing (markedTowerPhysicalLabelPool source.vertices frame source.marks color)
                (fun a => frame.owner a.val) q).elements.length)).prod)).prod *
          ((subtypeListing frame.vertices (fun q => q≠frame.root)).elements.map (fun q =>
            selectionSize (subtypeListing source.vertices (fun a => frame.owner a=q.val)).elements
              (fun a => decide (source.marks a.val)=decide (source.marks (frame.entry q.val))))).prod) *
          Factorial (selectionSize (markedTowerOriginalPhysicalLevelFrame source).vertices.elements (markedTowerPhysicalChildSlots frame)))).sum := by
  rw [marked_tower_whole_histogram_ENTIRE_varying_recursive_decoration_allocation_census state d ancestor positive loopless originalLoopless originalMarks originalCore mandatory]
  simp only [marked_tower_physical_ENTIRE_label_allocation_cell_factor_count]

end WholeHistogramDecoratedAllocationCensus


/-! Actual top-level canonical recovery across physical subtree grafts joins complete
recursive decoration/independent allocation fibers to fixed physical factors and
the genuine accepted FULL-histogram native child-lift census. -/

section GraftCanonicalLevel
variable (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
variable (loopless : Loopless (node.returnState state).relation)
variable (graph : MarkedTowerPhysicalGraftChoices state node loopless)

theorem marked_tower_graft_ENTIRE_header_deleted_reach (a b : state.carrier) :
    Reach (deleteVertex (markedTowerPhysicalGraftState state node loopless graph).relation state.header) a b ↔
      Reach (deleteVertex state.relation state.header) a b := by
  have same := marked_tower_graft_ENTIRE_parent_deleted_reach state node loopless graph
    (fun _ => True) (fun _ _ => trivial) state.header node.outsideHeader a b
  have originals : inside state.relation (fun _ => True)=state.relation := by
    funext x y; exact propext (by simp only [inside,true_and])
  have grafts : inside (markedTowerPhysicalGraftRelation state node loopless graph) (fun _ => True)=
      (markedTowerPhysicalGraftState state node loopless graph).relation := by
    funext x y; exact propext (by simp only [inside,true_and]; rfl)
  rw [originals,grafts] at same
  exact same

theorem marked_tower_graft_ENTIRE_header_deleted_partition (a b : state.carrier) :
    markedLevelLabel state a=markedLevelLabel state b ↔
      markedLevelLabel (markedTowerPhysicalGraftState state node loopless graph) a=
        markedLevelLabel (markedTowerPhysicalGraftState state node loopless graph) b := by
  have reach := and_congr (marked_tower_graft_ENTIRE_header_deleted_reach state node loopless graph a b).symm
    (marked_tower_graft_ENTIRE_header_deleted_reach state node loopless graph b a).symm
  exact component_eq_iff.trans (reach.trans component_eq_iff.symm)

noncomputable def markedTowerPhysicalGraftCanonicalLevelLabels :
    LabelIso (MarkedLevelVertex state) (MarkedLevelVertex (markedTowerPhysicalGraftState state node loopless graph)) where
  forward q := markedLevelLabel (markedTowerPhysicalGraftState state node loopless graph) (markedLevelEntry state q)
  backward r := markedLevelLabel state (markedLevelEntry (markedTowerPhysicalGraftState state node loopless graph) r)
  left_inverse q := by
    have member := (marked_level_entry_spec (markedTowerPhysicalGraftState state node loopless graph)
      (markedLevelLabel (markedTowerPhysicalGraftState state node loopless graph) (markedLevelEntry state q))).1
    exact ((marked_tower_graft_ENTIRE_header_deleted_partition state node loopless graph _ _).mpr member).trans
      (marked_level_entry_spec state q).1
  right_inverse r := by
    have member := (marked_level_entry_spec state
      (markedLevelLabel state (markedLevelEntry (markedTowerPhysicalGraftState state node loopless graph) r))).1
    exact ((marked_tower_graft_ENTIRE_header_deleted_partition state node loopless graph _ _).mp member).trans
      (marked_level_entry_spec (markedTowerPhysicalGraftState state node loopless graph) r).1

theorem marked_tower_graft_ENTIRE_canonical_level_owners (a : state.carrier) :
    (markedTowerPhysicalGraftCanonicalLevelLabels state node loopless graph).forward (markedLevelLabel state a)=
      markedLevelLabel (markedTowerPhysicalGraftState state node loopless graph) a :=
  (marked_tower_graft_ENTIRE_header_deleted_partition state node loopless graph _ _).mp
    (marked_level_entry_spec state (markedLevelLabel state a)).1

theorem marked_tower_graft_ENTIRE_region_one_top_cell (a b : state.carrier)
    (ha : node.region a) (hb : node.region b) : markedLevelLabel state a=markedLevelLabel state b := by
  apply component_eq_iff.mpr
  have move : ∀ x y,node.region x → node.region y → Reach (deleteVertex state.relation state.header) x y := by
    intro x y hx hy
    apply reach_mono _ (original_tower_node_strong state node x y hx hy)
    intro p q edge
    exact ⟨fun same => node.outsideHeader (same ▸ edge.1),
      fun same => node.outsideHeader (same ▸ edge.2.1),edge.2.2⟩
  exact ⟨move a b ha hb,move b a hb ha⟩

theorem marked_tower_graft_ENTIRE_top_cross_cell_arcs (a b : state.carrier)
    (different : markedLevelLabel state a≠markedLevelLabel state b) :
    (markedTowerPhysicalGraftState state node loopless graph).relation a b ↔ state.relation a b := by
  apply marked_tower_graft_ENTIRE_exterior_arcs
  by_cases ha : node.region a
  · exact Or.inr (fun hb => different (marked_tower_graft_ENTIRE_region_one_top_cell state node a b ha hb))
  · exact Or.inl ha

theorem marked_tower_graft_ENTIRE_canonical_level_entries (q : MarkedLevelVertex state) :
    markedLevelEntry (markedTowerPhysicalGraftState state node loopless graph)
      ((markedTowerPhysicalGraftCanonicalLevelLabels state node loopless graph).forward q)=markedLevelEntry state q := by
  let fresh := markedTowerPhysicalGraftState state node loopless graph
  let labels := markedTowerPhysicalGraftCanonicalLevelLabels state node loopless graph
  have owner := marked_tower_graft_ENTIRE_canonical_level_owners state node loopless graph
  by_cases root : q=markedLevelLabel state state.header
  · subst q
    rw [owner]
    exact (marked_level_entry_root fresh).trans (marked_level_entry_root state).symm
  · have member : markedLevelLabel fresh (markedLevelEntry state q)=labels.forward q := rfl
    have entry := (marked_level_entry_spec fresh (labels.forward q)).2.1
    have candidate : ∀ a b,¬(markedLevelLabel fresh a=labels.forward q) →
        markedLevelLabel fresh b=labels.forward q → fresh.relation a b → b=markedLevelEntry state q := by
      intro a b outside inside edge
      have bOwner : markedLevelLabel state b=q := label_iso_injective labels ((owner b).trans inside)
      have different : markedLevelLabel state a≠markedLevelLabel state b := by
        intro same
        exact outside ((owner a).symm.trans ((congrArg labels.forward same).trans ((owner b).trans inside)))
      exact (marked_level_entry_spec state q).2.1 a b (fun same => different (same.trans bOwner.symm)) bOwner
        ((marked_tower_graft_ENTIRE_top_cross_cell_arcs state node loopless graph a b different).mp edge)
    apply (common_entry_unique (E:=fresh.relation) (S:=fun a => markedLevelLabel fresh a=labels.forward q)
      (root:=fresh.header) (d:=markedLevelEntry state q) (e:=markedLevelEntry fresh (labels.forward q))
      (fun same => root (label_iso_injective labels ((owner state.header).trans same).symm)) member
      (fresh.strong fresh.header _) candidate entry).symm

noncomputable def markedTowerPhysicalGraftCanonicalFrameCoordinates :
    MarkedTowerPhysicalFrameCoordinates ⟨id,id,fun _ => rfl,fun _ => rfl⟩
      (markedTowerOriginalPhysicalLevelFrame state)
      (markedTowerOriginalPhysicalLevelFrame (markedTowerPhysicalGraftState state node loopless graph)) where
  quotient := markedTowerPhysicalGraftCanonicalLevelLabels state node loopless graph
  root := marked_tower_graft_ENTIRE_canonical_level_owners state node loopless graph state.header
  owner := marked_tower_graft_ENTIRE_canonical_level_owners state node loopless graph
  entry := marked_tower_graft_ENTIRE_canonical_level_entries state node loopless graph

theorem marked_tower_graft_ENTIRE_canonical_outer_arcs (q r : MarkedLevelVertex state) :
    markedLevelRelation (markedTowerPhysicalGraftState state node loopless graph)
      ((markedTowerPhysicalGraftCanonicalLevelLabels state node loopless graph).forward q)
      ((markedTowerPhysicalGraftCanonicalLevelLabels state node loopless graph).forward r) ↔
      markedLevelRelation state q r := by
  let labels := markedTowerPhysicalGraftCanonicalLevelLabels state node loopless graph
  have owner := marked_tower_graft_ENTIRE_canonical_level_owners state node loopless graph
  constructor
  · rintro ⟨different,a,b,ha,hb,edge⟩
    have aOwner := label_iso_injective labels ((owner a).trans ha)
    have bOwner := label_iso_injective labels ((owner b).trans hb)
    have separated : q≠r := fun same => different (congrArg labels.forward same)
    refine ⟨separated,a,b,aOwner,bOwner,?_⟩
    exact (marked_tower_graft_ENTIRE_top_cross_cell_arcs state node loopless graph a b
      (fun same => separated (aOwner.symm.trans (same.trans bOwner)))).mp edge
  · rintro ⟨different,a,b,ha,hb,edge⟩
    refine ⟨fun same => different (label_iso_injective labels same),a,b,
      (owner a).symm.trans (congrArg labels.forward ha),
      (owner b).symm.trans (congrArg labels.forward hb),?_⟩
    exact (marked_tower_graft_ENTIRE_top_cross_cell_arcs state node loopless graph a b
      (fun same => different (ha.symm.trans (same.trans hb)))).mpr edge

theorem marked_tower_graft_ENTIRE_canonical_source_columns (a : state.carrier) (q : MarkedLevelVertex state)
    (outside : markedLevelLabel state a≠q) :
    (markedTowerPhysicalGraftState state node loopless graph).relation a
      (markedLevelEntry (markedTowerPhysicalGraftState state node loopless graph)
        ((markedTowerPhysicalGraftCanonicalLevelLabels state node loopless graph).forward q)) ↔
      state.relation a (markedLevelEntry state q) := by
  have entry := marked_tower_graft_ENTIRE_canonical_level_entries state node loopless graph q
  have moved := congrArg (fun b : state.carrier => (markedTowerPhysicalGraftState state node loopless graph).relation a b) entry
  exact (Iff.of_eq moved).trans
    (marked_tower_graft_ENTIRE_top_cross_cell_arcs state node loopless graph a (markedLevelEntry state q)
      (fun same => outside (same.trans (marked_level_entry_spec state q).1)))
end GraftCanonicalLevel

section IdentityFrameAllocations
variable {C : Type u} (vertices : FiniteListing C)
variable (first second : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (coords : MarkedTowerPhysicalFrameCoordinates ⟨id,id,fun _ => rfl,fun _ => rfl⟩ first second)

include coords in
theorem marked_tower_physical_identity_ENTIRE_header_entry : second.entry second.root=first.entry first.root := by
  rw [←coords.root]
  exact coords.entry first.root

noncomputable def markedTowerPhysicalIdentityFrameCoordinatesSymm :
    MarkedTowerPhysicalFrameCoordinates ⟨id,id,fun _ => rfl,fun _ => rfl⟩ second first where
  quotient := coords.quotient.symm
  root := by rw [←coords.root]; exact coords.quotient.left_inverse first.root
  owner a := by
    have same := congrArg coords.quotient.backward (coords.owner a)
    exact same.symm.trans (coords.quotient.left_inverse (first.owner a))
  entry r := by
    have same := coords.entry (coords.quotient.backward r)
    rw [coords.quotient.right_inverse] at same
    exact same.symm

theorem marked_tower_physical_identity_ENTIRE_color_fiber_count
    (levels : LabelIso first.quotient second.quotient)
    (header : second.entry second.root=first.entry first.root)
    (owner : C → first.quotient) (other : C → second.quotient)
    (owners : ∀ a,levels.forward (owner a)=other a) (color : Bool) (q : first.quotient) :
    (tagFiberListing (markedTowerPhysicalLabelPool vertices first marks color) (fun a => owner a.val) q).elements.length=
      (tagFiberListing (markedTowerPhysicalLabelPool vertices second marks color)
        (fun a => other a.val) (levels.forward q)).elements.length := by
  let forward := fun a : TagFiber (fun a : {a : C // a≠first.entry first.root ∧ decide (marks a)=color} => owner a.val) q =>
    (⟨⟨a.val.val,fun same => a.val.property.1 (same.trans header),a.val.property.2⟩,
      (owners a.val.val).symm.trans (congrArg levels.forward a.property)⟩ :
        TagFiber (fun a : {a : C // a≠second.entry second.root ∧ decide (marks a)=color} => other a.val) (levels.forward q))
  let backward := fun a : TagFiber (fun a : {a : C // a≠second.entry second.root ∧ decide (marks a)=color} => other a.val) (levels.forward q) =>
    (⟨⟨a.val.val,fun same => a.val.property.1 (same.trans header.symm),a.val.property.2⟩,
      label_iso_injective levels ((owners a.val.val).trans a.property)⟩ :
        TagFiber (fun a : {a : C // a≠first.entry first.root ∧ decide (marks a)=color} => owner a.val) q)
  exact bijection_listing_length _ _ forward backward
    (fun _ => Subtype.ext (Subtype.ext rfl)) (fun _ => Subtype.ext (Subtype.ext rfl))

noncomputable def markedTowerPhysicalIdentityAllocationTransport
    (allocation : MarkedTowerPhysicalLabelAllocation vertices first marks) :
    MarkedTowerPhysicalLabelAllocation vertices second marks where
  owner a := coords.quotient.forward (allocation.owner a)
  entry r := allocation.entry (coords.quotient.backward r)
  headerOwner := by
    rw [marked_tower_physical_identity_ENTIRE_header_entry first second coords,allocation.headerOwner,coords.root]
  headerEntry := by
    rw [←coords.root,coords.quotient.left_inverse,allocation.headerEntry]
    exact (coords.entry first.root).symm
  entryIn r := by rw [allocation.entryIn,coords.quotient.right_inverse]
  entryColor r proper := by
    have away : coords.quotient.backward r≠first.root := by
      intro same
      exact proper ((coords.quotient.right_inverse r).symm.trans ((congrArg coords.quotient.forward same).trans coords.root))
    have entry := coords.entry (coords.quotient.backward r)
    rw [coords.quotient.right_inverse] at entry
    exact (allocation.entryColor _ away).trans (congrArg (fun a => decide (marks a)) entry.symm)
  populations color r := by
    have original := marked_tower_physical_identity_ENTIRE_color_fiber_count vertices first second marks coords.quotient
      (marked_tower_physical_identity_ENTIRE_header_entry first second coords) first.owner second.owner coords.owner color (coords.quotient.backward r)
    have assigned := marked_tower_physical_identity_ENTIRE_color_fiber_count vertices first second marks coords.quotient
      (marked_tower_physical_identity_ENTIRE_header_entry first second coords) allocation.owner
      (fun a => coords.quotient.forward (allocation.owner a)) (fun _ => rfl) color (coords.quotient.backward r)
    rw [coords.quotient.right_inverse] at original assigned
    exact original.symm.trans ((allocation.populations color _).trans assigned)

noncomputable def markedTowerPhysicalIdentityAllocationLabels :
    LabelIso (MarkedTowerPhysicalLabelAllocation vertices first marks) (MarkedTowerPhysicalLabelAllocation vertices second marks) where
  forward := markedTowerPhysicalIdentityAllocationTransport vertices first second marks coords
  backward := markedTowerPhysicalIdentityAllocationTransport vertices second first marks
    (markedTowerPhysicalIdentityFrameCoordinatesSymm first second coords)
  left_inverse allocation := by
    apply marked_tower_physical_label_allocation_ENTIRE_ext
    · funext a; exact coords.quotient.left_inverse (allocation.owner a)
    · funext q; exact congrArg allocation.entry (coords.quotient.left_inverse q)
  right_inverse allocation := by
    apply marked_tower_physical_label_allocation_ENTIRE_ext
    · funext a; exact coords.quotient.right_inverse (allocation.owner a)
    · funext r; exact congrArg allocation.entry (coords.quotient.right_inverse r)

include coords in
theorem marked_tower_physical_identity_ENTIRE_allocation_count :
    finiteCardinality ⟨markedTowerPhysicalLabelAllocationListing vertices first marks⟩=
      finiteCardinality ⟨markedTowerPhysicalLabelAllocationListing vertices second marks⟩ := by
  let labels := markedTowerPhysicalIdentityAllocationLabels vertices first second marks coords
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

noncomputable def markedTowerPhysicalIdentityChildSlotLabels :
    LabelIso {q : first.quotient // markedTowerPhysicalChildSlots first q}
      {r : second.quotient // markedTowerPhysicalChildSlots second r} where
  forward q := ⟨coords.quotient.forward q.val,
    (by
      refine ⟨?_,(marked_tower_physical_matched_ALL_fat_cells coords q.val).mp q.property.2⟩
      intro same
      exact q.property.1 (label_iso_injective coords.quotient (same.trans coords.root.symm)))⟩
  backward r := ⟨coords.quotient.backward r.val,
    (by
      refine ⟨?_,?_⟩
      · intro same
        exact r.property.1 ((coords.quotient.right_inverse r.val).symm.trans ((congrArg coords.quotient.forward same).trans coords.root))
      · apply (marked_tower_physical_matched_ALL_fat_cells coords (coords.quotient.backward r.val)).mpr
        rw [coords.quotient.right_inverse]
        exact r.property.2)⟩
  left_inverse q := Subtype.ext (coords.quotient.left_inverse q.val)
  right_inverse r := Subtype.ext (coords.quotient.right_inverse r.val)

include coords in
theorem marked_tower_physical_identity_ENTIRE_child_slot_count :
    selectionSize first.vertices.elements (markedTowerPhysicalChildSlots first)=
      selectionSize second.vertices.elements (markedTowerPhysicalChildSlots second) := by
  let labels := markedTowerPhysicalIdentityChildSlotLabels first second coords
  have count := bijection_listing_length
    (subtypeListing first.vertices (markedTowerPhysicalChildSlots first))
    (subtypeListing second.vertices (markedTowerPhysicalChildSlots second))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  simpa only [subtypeListing_length,selectionSize] using count
end IdentityFrameAllocations

noncomputable def markedTowerAllocatedPhysicalChildSlotLabels
    (state : MarkedStrongState.{u})
    (allocation : MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks) :
    LabelIso {q : MarkedLevelVertex state // markedTowerPhysicalChildSlots
      (markedTowerPhysicalAllocatedLevelFrame state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation) q}
      {q : MarkedLevelVertex state // markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) q} where
  forward q := ⟨q.val,(marked_tower_physical_ENTIRE_allocated_native_slot_colors state.vertices
    (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation q.val).2.mpr q.property⟩
  backward q := ⟨q.val,(marked_tower_physical_ENTIRE_allocated_native_slot_colors state.vertices
    (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation q.val).2.mp q.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

noncomputable def markedTowerAllocatedCompleteDecorationChildPermutationLabels
    (state : MarkedStrongState.{u})
    (allocation : MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks)
    (loopless : Loopless state.relation) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    LabelIso (MarkedTowerAllocatedIndependentDecorationFiber state allocation)
      (LabelIso {q : MarkedLevelVertex state // markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) q}
        {q : MarkedLevelVertex state // markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) q}) :=
  (markedTowerAllocatedIndependentDecorationFiberLabels state allocation loopless accepted).trans
    ((markedTowerAllocatedActualChildNameFiberLabels state allocation).trans
      ((markedTowerPhysicalChildPermutationNamingIso
        (markedTowerPhysicalAllocatedLevelFrame state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation)).trans
        (markedTowerChildPermutationConjugation (markedTowerAllocatedPhysicalChildSlotLabels state allocation))))

section GraftCanonicalCensus
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (loopless : Loopless (OriginalTowerReturnNode.returnState state
  (markedTowerOriginalAncestorNode state d ancestor positive)).relation)
variable (originalLoopless : Loopless state.relation)
variable (originalMarks : state.AllMarksValid) (originalCore : CoreSelfcoreShape state)
variable (mandatory : Nat)

noncomputable def markedTowerWholeHistogramSourceCanonicalFrameCoordinates
    (E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory) :
    MarkedTowerPhysicalFrameCoordinates ⟨id,id,fun _ => rfl,fun _ => rfl⟩
      (markedTowerOriginalPhysicalLevelFrame state)
      (markedTowerOriginalPhysicalLevelFrame
        (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E)) :=
  markedTowerPhysicalGraftCanonicalFrameCoordinates state (markedTowerOriginalAncestorNode state d ancestor positive)
    loopless (markedTowerPhysicalGraftExtract state _ loopless E.val.val)

noncomputable def markedTowerWholeHistogramSourcePhysicalAllocationLabels
    (E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory) :
    LabelIso (MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks)
      (MarkedTowerPhysicalLabelAllocation
        (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E).vertices
        (markedTowerOriginalPhysicalLevelFrame
          (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E))
        (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E).marks) :=
  markedTowerPhysicalIdentityAllocationLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state)
    (markedTowerOriginalPhysicalLevelFrame
      (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E)) state.marks
    (markedTowerWholeHistogramSourceCanonicalFrameCoordinates state d ancestor positive loopless mandatory E)

theorem marked_tower_whole_histogram_SOURCE_ENTIRE_allocation_factors_constant
    (E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory) :
    let source := markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E
    finiteCardinality ⟨markedTowerPhysicalLabelAllocationListing source.vertices (markedTowerOriginalPhysicalLevelFrame source) source.marks⟩=
      finiteCardinality ⟨markedTowerPhysicalLabelAllocationListing state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks⟩ := by
  let labels := markedTowerWholeHistogramSourcePhysicalAllocationLabels state d ancestor positive loopless mandatory E
  exact (cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse).symm

theorem marked_tower_whole_histogram_SOURCE_ENTIRE_child_naming_factor_constant
    (E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory) :
    let source := markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E
    selectionSize (markedTowerOriginalPhysicalLevelFrame source).vertices.elements
        (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame source))=
      selectionSize (markedTowerOriginalPhysicalLevelFrame state).vertices.elements
        (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state)) :=
  (marked_tower_physical_identity_ENTIRE_child_slot_count (markedTowerOriginalPhysicalLevelFrame state)
    (markedTowerOriginalPhysicalLevelFrame
      (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E))
    (markedTowerWholeHistogramSourceCanonicalFrameCoordinates state d ancestor positive loopless mandatory E)).symm

noncomputable def markedTowerWholeHistogramSourceCompleteDecorationPermutationLabels
    (E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory)
    (allocation : MarkedTowerPhysicalLabelAllocation
      (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E).vertices
      (markedTowerOriginalPhysicalLevelFrame
        (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E))
      (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E).marks) :
    LabelIso (MarkedTowerAllocatedIndependentDecorationFiber
      (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E) allocation)
      (LabelIso {q : MarkedLevelVertex state // markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) q}
        {q : MarkedLevelVertex state // markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) q}) := by
  let source := markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E
  let children := markedTowerPhysicalIdentityChildSlotLabels (markedTowerOriginalPhysicalLevelFrame state)
    (markedTowerOriginalPhysicalLevelFrame source)
    (markedTowerWholeHistogramSourceCanonicalFrameCoordinates state d ancestor positive loopless mandatory E)
  exact (markedTowerAllocatedCompleteDecorationChildPermutationLabels source allocation
    (markedTowerWholeHistogramCanonicalSourceLoopless state d ancestor positive loopless originalLoopless mandatory E) E.val.property).trans
    (markedTowerChildPermutationConjugation children.symm)

noncomputable def markedTowerWholeHistogramSourceCompleteDecorationAllocationLabels
    (E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory) :
    LabelIso
      (Sigma (fun allocation : MarkedTowerPhysicalLabelAllocation
        (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E).vertices
        (markedTowerOriginalPhysicalLevelFrame
          (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E))
        (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E).marks =>
        MarkedTowerAllocatedIndependentDecorationFiber
          (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E) allocation))
      ((MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks) ×
        (LabelIso {q : MarkedLevelVertex state // markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) q}
          {q : MarkedLevelVertex state // markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) q})) := by
  let source := markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E
  let permutations := fun allocation => markedTowerWholeHistogramSourceCompleteDecorationPermutationLabels
    state d ancestor positive loopless originalLoopless mandatory E allocation
  let named : LabelIso
      (Sigma (fun allocation : MarkedTowerPhysicalLabelAllocation source.vertices (markedTowerOriginalPhysicalLevelFrame source) source.marks =>
        MarkedTowerAllocatedIndependentDecorationFiber source allocation))
      ((MarkedTowerPhysicalLabelAllocation source.vertices (markedTowerOriginalPhysicalLevelFrame source) source.marks) ×
        (LabelIso {q : MarkedLevelVertex state // markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) q}
          {q : MarkedLevelVertex state // markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) q})) := {
    forward data := (data.fst,(permutations data.fst).forward data.snd)
    backward data := ⟨data.fst,(permutations data.fst).backward data.snd⟩
    left_inverse := fun data => Sigma.ext rfl (heq_of_eq ((permutations data.fst).left_inverse data.snd))
    right_inverse := fun data => Prod.ext rfl ((permutations data.fst).right_inverse data.snd) }
  exact named.trans (productTransportLabels
    (markedTowerWholeHistogramSourcePhysicalAllocationLabels state d ancestor positive loopless mandatory E).symm
    ⟨id,id,fun _ => rfl,fun _ => rfl⟩)

noncomputable def markedTowerWholeHistogramSourceCompleteDecoratedCensusLabels :
    LabelIso
      (Sigma (fun E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory =>
        Sigma (fun allocation : MarkedTowerPhysicalLabelAllocation
          (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E).vertices
          (markedTowerOriginalPhysicalLevelFrame
            (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E))
          (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E).marks =>
          MarkedTowerAllocatedIndependentDecorationFiber
            (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E) allocation)))
      ((MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory) ×
        ((MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks) ×
          (LabelIso {q : MarkedLevelVertex state // markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) q}
            {q : MarkedLevelVertex state // markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) q}))) where
  forward data := (data.fst,(markedTowerWholeHistogramSourceCompleteDecorationAllocationLabels
    state d ancestor positive loopless originalLoopless mandatory data.fst).forward data.snd)
  backward data := ⟨data.fst,(markedTowerWholeHistogramSourceCompleteDecorationAllocationLabels
    state d ancestor positive loopless originalLoopless mandatory data.fst).backward data.snd⟩
  left_inverse data := Sigma.ext rfl (heq_of_eq ((markedTowerWholeHistogramSourceCompleteDecorationAllocationLabels
    state d ancestor positive loopless originalLoopless mandatory data.fst).left_inverse data.snd))
  right_inverse data := Prod.ext rfl ((markedTowerWholeHistogramSourceCompleteDecorationAllocationLabels
    state d ancestor positive loopless originalLoopless mandatory data.fst).right_inverse data.snd)

theorem marked_tower_whole_histogram_SOURCE_ENTIRE_recursive_decoration_factorization :
    finiteCardinality ⟨markedTowerWholeHistogramIndependentDecoratedCensusListing state d ancestor positive loopless
      originalLoopless originalMarks originalCore mandatory⟩=
    finiteCardinality ⟨markedTowerWholeActualHistogramFiberListing state d ancestor positive loopless originalMarks originalCore mandatory⟩ *
      (finiteCardinality ⟨markedTowerPhysicalLabelAllocationListing state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks⟩ *
        Factorial (selectionSize (markedTowerOriginalPhysicalLevelFrame state).vertices.elements
          (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state)))) := by
  let graphs := markedTowerWholeActualHistogramFiberListing state d ancestor positive loopless originalMarks originalCore mandatory
  let factor := finiteCardinality ⟨markedTowerPhysicalLabelAllocationListing state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks⟩ *
    Factorial (selectionSize (markedTowerOriginalPhysicalLevelFrame state).vertices.elements
      (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state)))
  have functions : (fun E : MarkedTowerWholeActualHistogramGraphs state d ancestor positive loopless mandatory =>
      let source := markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E
      finiteCardinality ⟨markedTowerPhysicalLabelAllocationListing source.vertices (markedTowerOriginalPhysicalLevelFrame source) source.marks⟩ *
        Factorial (selectionSize (markedTowerOriginalPhysicalLevelFrame source).vertices.elements
          (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame source))))=(fun _ => factor) := by
    funext E
    dsimp only
    exact (congrArg (fun a => a*Factorial (selectionSize (markedTowerOriginalPhysicalLevelFrame
      (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E)).vertices.elements
      (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame
        (markedTowerWholeHistogramCanonicalSourceState state d ancestor positive loopless mandatory E)))))
      (marked_tower_whole_histogram_SOURCE_ENTIRE_allocation_factors_constant state d ancestor positive loopless mandatory E)).trans
      (congrArg (fun b => finiteCardinality ⟨markedTowerPhysicalLabelAllocationListing state.vertices
        (markedTowerOriginalPhysicalLevelFrame state) state.marks⟩*Factorial b)
        (marked_tower_whole_histogram_SOURCE_ENTIRE_child_naming_factor_constant state d ancestor positive loopless mandatory E))
  have count := marked_tower_whole_histogram_ENTIRE_varying_recursive_decoration_allocation_census
    state d ancestor positive loopless originalLoopless originalMarks originalCore mandatory
  exact count.trans ((congrArg (fun f => (graphs.elements.map f).sum) functions).trans
    ((sum_map_constant graphs.elements factor).trans
      (congrArg (fun n => n*factor) (cardinality_from_listing ⟨graphs⟩ graphs).symm)))

theorem marked_tower_whole_histogram_SOURCE_ENTIRE_recursive_decorated_native_census :
    let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
    (finiteCardinality ⟨markedTowerWholeHistogramIndependentDecoratedCensusListing state d ancestor positive loopless
      originalLoopless originalMarks originalCore mandatory⟩ : Int)=
    (if MarkedTowerIndependentLevelCoreBase parent then
      ((markedLevelVertices parent).elements.map
        (markedTowerWholeHistogramNativeChildLiftSum state d ancestor positive loopless mandatory)).prod else 0) *
      ((finiteCardinality ⟨markedTowerPhysicalLabelAllocationListing state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks⟩ *
        Factorial (selectionSize (markedTowerOriginalPhysicalLevelFrame state).vertices.elements
          (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state)))) : Nat) := by
  dsimp only
  rw [marked_tower_whole_histogram_SOURCE_ENTIRE_recursive_decoration_factorization state d ancestor positive loopless
    originalLoopless originalMarks originalCore mandatory,
    Int.natCast_mul,marked_tower_whole_joint_core_ENTIRE_actual_histogram_fiber_native_census state d ancestor positive loopless
      originalMarks originalCore mandatory]

theorem marked_tower_whole_histogram_SOURCE_ENTIRE_recursive_decorated_multinomial_native_census :
    let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
    let frame := markedTowerOriginalPhysicalLevelFrame state
    (finiteCardinality ⟨markedTowerWholeHistogramIndependentDecoratedCensusListing state d ancestor positive loopless
      originalLoopless originalMarks originalCore mandatory⟩ : Int)=
    (if MarkedTowerIndependentLevelCoreBase parent then
      ((markedLevelVertices parent).elements.map
        (markedTowerWholeHistogramNativeChildLiftSum state d ancestor positive loopless mandatory)).prod else 0) *
      ((((boolListing.elements.map (fun color =>
        Factorial (markedTowerPhysicalLabelPool state.vertices frame state.marks color).elements.length /
          (frame.vertices.elements.map (fun q => Factorial
            (tagFiberListing (markedTowerPhysicalLabelPool state.vertices frame state.marks color)
              (fun a => frame.owner a.val) q).elements.length)).prod)).prod *
        ((subtypeListing frame.vertices (fun q => q≠frame.root)).elements.map (fun q =>
          selectionSize (subtypeListing state.vertices (fun a => frame.owner a=q.val)).elements
            (fun a => decide (state.marks a.val)=decide (state.marks (frame.entry q.val))))).prod) *
        Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) : Nat) := by
  dsimp only
  rw [marked_tower_whole_histogram_SOURCE_ENTIRE_recursive_decorated_native_census state d ancestor positive loopless
    originalLoopless originalMarks originalCore mandatory,
    marked_tower_physical_ENTIRE_label_allocation_cell_factor_count]
end GraftCanonicalCensus




/-! Both maps on complete independently chosen native level contents. Physical
source columns and actual returned-child codes remain in the populations. -/
section OrderedNativePhysicalContents
variable {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (ret : Option frame.quotient)
variable (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
  (markedTowerPhysicalChildSlots frame) ret)
variable (indexing : LabelIso (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
  {q : frame.quotient // markedTowerPhysicalChildSlots frame q})

abbrev MarkedTowerPhysicalNativeOuter :=
  LevelMarkedFlatGraph frame.quotient frame.root
    (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q) ret

abbrev MarkedTowerNumericNativeOuter :=
  LevelCanonicalChildWordGraph (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks))
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) ret.isSome

noncomputable def markedTowerPhysicalNativeNumericSlots :=
  levelNamedCanonicalInputLabels frame.vertices colors indexing

noncomputable def markedTowerPhysicalNativeNumericOuterLabels :
    LabelIso (MarkedTowerPhysicalNativeOuter frame marks ret) (MarkedTowerNumericNativeOuter frame marks ret) :=
  levelNamedCanonicalGraphLabels frame.vertices colors indexing

abbrev MarkedTowerPhysicalNativeSources (outer : MarkedTowerPhysicalNativeOuter frame marks ret) :=
  ∀ arc : SelfcoreTowerArc outer.val,
    {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a}

abbrev MarkedTowerNumericNativeSources (outer : MarkedTowerNumericNativeOuter frame marks ret) :=
  ∀ arc : SelfcoreTowerArc outer.val,
    {selected : SelfcoreTowerCell frame.owner
      ((markedTowerPhysicalNativeNumericSlots frame marks ret colors indexing).backward arc.val.1) → Prop // ∃ a,selected a}

abbrev MarkedTowerPhysicalNativeChildren :=
  ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
    MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q.val))

abbrev MarkedTowerNumericNativeChildren :=
  ∀ i : Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)),
    MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner (indexing.forward i).val))

noncomputable def markedTowerPhysicalNativeNumericArcLabels
    (outer : MarkedTowerPhysicalNativeOuter frame marks ret) :
    LabelIso (SelfcoreTowerArc outer.val)
      (SelfcoreTowerArc ((markedTowerPhysicalNativeNumericOuterLabels frame marks ret colors indexing).forward outer).val) where
  forward arc := ⟨((markedTowerPhysicalNativeNumericSlots frame marks ret colors indexing).forward arc.val.1,
    (markedTowerPhysicalNativeNumericSlots frame marks ret colors indexing).forward arc.val.2),by
    change outer.val
      ((markedTowerPhysicalNativeNumericSlots frame marks ret colors indexing).backward
        ((markedTowerPhysicalNativeNumericSlots frame marks ret colors indexing).forward arc.val.1))
      ((markedTowerPhysicalNativeNumericSlots frame marks ret colors indexing).backward
        ((markedTowerPhysicalNativeNumericSlots frame marks ret colors indexing).forward arc.val.2))
    rw [LabelIso.left_inverse,LabelIso.left_inverse]
    exact arc.property⟩
  backward arc := ⟨((markedTowerPhysicalNativeNumericSlots frame marks ret colors indexing).backward arc.val.1,
    (markedTowerPhysicalNativeNumericSlots frame marks ret colors indexing).backward arc.val.2),arc.property⟩
  left_inverse arc := by
    apply Subtype.ext
    apply Prod.ext
    · exact (markedTowerPhysicalNativeNumericSlots frame marks ret colors indexing).left_inverse arc.val.1
    · exact (markedTowerPhysicalNativeNumericSlots frame marks ret colors indexing).left_inverse arc.val.2
  right_inverse arc := by
    apply Subtype.ext
    apply Prod.ext
    · exact (markedTowerPhysicalNativeNumericSlots frame marks ret colors indexing).right_inverse arc.val.1
    · exact (markedTowerPhysicalNativeNumericSlots frame marks ret colors indexing).right_inverse arc.val.2

noncomputable def markedTowerPhysicalNativeNumericArcCellLabels
    (outer : MarkedTowerPhysicalNativeOuter frame marks ret) (arc : SelfcoreTowerArc outer.val) :
    LabelIso (SelfcoreTowerCell frame.owner arc.val.1)
      (SelfcoreTowerCell frame.owner
        ((markedTowerPhysicalNativeNumericSlots frame marks ret colors indexing).backward
          ((markedTowerPhysicalNativeNumericArcLabels frame marks ret colors indexing outer).forward arc).val.1)) where
  forward a := ⟨a.val,by
    change frame.owner a.val=(markedTowerPhysicalNativeNumericSlots frame marks ret colors indexing).backward
      ((markedTowerPhysicalNativeNumericSlots frame marks ret colors indexing).forward arc.val.1)
    rw [LabelIso.left_inverse]
    exact a.property⟩
  backward a := ⟨a.val,by
    have member := a.property
    change frame.owner a.val=(markedTowerPhysicalNativeNumericSlots frame marks ret colors indexing).backward
      ((markedTowerPhysicalNativeNumericSlots frame marks ret colors indexing).forward arc.val.1) at member
    rwa [LabelIso.left_inverse] at member⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

noncomputable def markedTowerPhysicalNonemptyColumnLabels {A B : Type u} (labels : LabelIso A B) :
    LabelIso {selected : A → Prop // ∃ a,selected a} {selected : B → Prop // ∃ b,selected b} where
  forward selected := ⟨fun b => selected.val (labels.backward b),by
    obtain ⟨a,member⟩ := selected.property
    exact ⟨labels.forward a,by simpa only [labels.left_inverse] using member⟩⟩
  backward selected := ⟨fun a => selected.val (labels.forward a),by
    obtain ⟨b,member⟩ := selected.property
    exact ⟨labels.backward b,by simpa only [labels.right_inverse] using member⟩⟩
  left_inverse selected := Subtype.ext (funext (fun a => congrArg selected.val (labels.left_inverse a)))
  right_inverse selected := Subtype.ext (funext (fun b => congrArg selected.val (labels.right_inverse b)))

noncomputable def markedTowerPhysicalNativeNumericSourceLabels
    (outer : MarkedTowerPhysicalNativeOuter frame marks ret) :
    LabelIso (MarkedTowerPhysicalNativeSources frame marks ret outer)
      (MarkedTowerNumericNativeSources frame marks ret colors indexing
        ((markedTowerPhysicalNativeNumericOuterLabels frame marks ret colors indexing).forward outer)) :=
  (dependentPiFiberwiseLabels _ _ (fun arc => markedTowerPhysicalNonemptyColumnLabels
    (markedTowerPhysicalNativeNumericArcCellLabels frame marks ret colors indexing outer arc))).trans
    (dependentPiReindexLabels (markedTowerPhysicalNativeNumericArcLabels frame marks ret colors indexing outer)
      (fun arc => {selected : SelfcoreTowerCell frame.owner
        ((markedTowerPhysicalNativeNumericSlots frame marks ret colors indexing).backward arc.val.1) → Prop // ∃ a,selected a})).symm

noncomputable def markedTowerPhysicalNativeFatChildIndexLabels :
    LabelIso (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
      {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} where
  forward i := ⟨(indexing.forward i).val,(indexing.forward i).property.2⟩
  backward q := indexing.backward ⟨q.val,by
    refine ⟨?_,q.property⟩
    intro root
    obtain ⟨a,b,ha,hb,different⟩ := q.property
    exact different ((frame.singletonRoot a (ha.trans root)).trans (frame.singletonRoot b (hb.trans root)).symm)⟩
  left_inverse i := indexing.left_inverse i
  right_inverse q := by
    apply Subtype.ext
    exact congrArg (fun r : {q : frame.quotient // markedTowerPhysicalChildSlots frame q} => r.val)
      (indexing.right_inverse _)

noncomputable def markedTowerPhysicalNativeNumericChildLabels :
    LabelIso (MarkedTowerPhysicalNativeChildren frame) (MarkedTowerNumericNativeChildren frame indexing) :=
  dependentPiReindexLabels (markedTowerPhysicalNativeFatChildIndexLabels frame indexing)
    (fun q => MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q.val)))

abbrev MarkedTowerPhysicalNativeContents :=
  Sigma (fun outer : MarkedTowerPhysicalNativeOuter frame marks ret =>
    MarkedTowerPhysicalNativeSources frame marks ret outer × MarkedTowerPhysicalNativeChildren frame)

abbrev MarkedTowerNumericNativeContents :=
  Sigma (fun outer : MarkedTowerNumericNativeOuter frame marks ret =>
    MarkedTowerNumericNativeSources frame marks ret colors indexing outer × MarkedTowerNumericNativeChildren frame indexing)

noncomputable def markedTowerPhysicalNativeNumericContentsLabels :
    LabelIso (MarkedTowerPhysicalNativeContents frame marks ret)
      (MarkedTowerNumericNativeContents frame marks ret colors indexing) :=
  (sigmaFiberwiseLabels _ _ (fun outer => productTransportLabels
    (markedTowerPhysicalNativeNumericSourceLabels frame marks ret colors indexing outer)
    (markedTowerPhysicalNativeNumericChildLabels frame indexing))).trans
    (dependentSigmaReindexLabels (markedTowerPhysicalNativeNumericOuterLabels frame marks ret colors indexing)
      (fun outer => MarkedTowerNumericNativeSources frame marks ret colors indexing outer ×
        MarkedTowerNumericNativeChildren frame indexing))


noncomputable def markedTowerPhysicalNativeContentsFrame
    (outer : MarkedTowerPhysicalNativeOuter frame marks ret) : MarkedTowerPhysicalLevelFrame C where
  quotient := frame.quotient
  vertices := frame.vertices
  root := frame.root
  owner := frame.owner
  entry := frame.entry
  entryIn := frame.entryIn
  outer := ⟨outer.val,outer.property.strong,outer.property.loopless,
    flat_root_reducible frame.vertices.elements frame.vertices.complete (outer.property.strong frame.root) outer.property.flat⟩
  flat := outer.property.flat
  singletonRoot := frame.singletonRoot

noncomputable def markedTowerPhysicalNativeContentsCode
    (contents : MarkedTowerPhysicalNativeContents frame marks ret) : MarkedTowerPhysicalTreeCode C :=
  .node (markedTowerPhysicalNativeContentsFrame frame marks ret contents.fst) contents.snd.1
    (fun q fat => contents.snd.2 ⟨q,fat⟩)

noncomputable def markedTowerNumericNativeContentsCode
    (contents : MarkedTowerNumericNativeContents frame marks ret colors indexing) : MarkedTowerPhysicalTreeCode C :=
  markedTowerPhysicalNativeContentsCode frame marks ret
    ((markedTowerPhysicalNativeNumericContentsLabels frame marks ret colors indexing).backward contents)

theorem marked_tower_physical_native_ENTIRE_contents_code_roundtrip
    (contents : MarkedTowerPhysicalNativeContents frame marks ret) :
    markedTowerNumericNativeContentsCode frame marks ret colors indexing
      ((markedTowerPhysicalNativeNumericContentsLabels frame marks ret colors indexing).forward contents)=
      markedTowerPhysicalNativeContentsCode frame marks ret contents :=
  congrArg (markedTowerPhysicalNativeContentsCode frame marks ret)
    ((markedTowerPhysicalNativeNumericContentsLabels frame marks ret colors indexing).left_inverse contents)

theorem marked_tower_physical_native_ENTIRE_contents_numeric_roundtrip
    (contents : MarkedTowerNumericNativeContents frame marks ret colors indexing) :
    (markedTowerPhysicalNativeNumericContentsLabels frame marks ret colors indexing).forward
      ((markedTowerPhysicalNativeNumericContentsLabels frame marks ret colors indexing).backward contents)=contents :=
  (markedTowerPhysicalNativeNumericContentsLabels frame marks ret colors indexing).right_inverse contents

theorem marked_tower_physical_native_ENTIRE_contents_child_coordinates
    (contents : MarkedTowerPhysicalNativeContents frame marks ret)
    (i : Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) :
    ((markedTowerPhysicalNativeNumericContentsLabels frame marks ret colors indexing).forward contents).snd.2 i=
      contents.snd.2 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).forward i) := rfl

theorem marked_tower_physical_native_ENTIRE_contents_source_coordinates
    (contents : MarkedTowerPhysicalNativeContents frame marks ret) (arc : SelfcoreTowerArc contents.fst.val)
    (a : SelfcoreTowerCell frame.owner arc.val.1) :
    ((((markedTowerPhysicalNativeNumericContentsLabels frame marks ret colors indexing).forward contents).snd.1
      ((markedTowerPhysicalNativeNumericArcLabels frame marks ret colors indexing contents.fst).forward arc)).val
        ((markedTowerPhysicalNativeNumericArcCellLabels frame marks ret colors indexing contents.fst arc).forward a)) ↔
      (contents.snd.1 arc).val a := by
  change ((dependentPiPushforward
    (markedTowerPhysicalNativeNumericArcLabels frame marks ret colors indexing contents.fst)
    (fun newArc => {selected : SelfcoreTowerCell frame.owner
      ((markedTowerPhysicalNativeNumericSlots frame marks ret colors indexing).backward newArc.val.1) → Prop // ∃ a,selected a})
    (fun oldArc => (markedTowerPhysicalNonemptyColumnLabels
      (markedTowerPhysicalNativeNumericArcCellLabels frame marks ret colors indexing contents.fst oldArc)).forward
        (contents.snd.1 oldArc)))
    ((markedTowerPhysicalNativeNumericArcLabels frame marks ret colors indexing contents.fst).forward arc)).val _ ↔ _
  rw [dependent_pi_pushforward_at_forward]
  change (contents.snd.1 arc).val
    ((markedTowerPhysicalNativeNumericArcCellLabels frame marks ret colors indexing contents.fst arc).backward
      ((markedTowerPhysicalNativeNumericArcCellLabels frame marks ret colors indexing contents.fst arc).forward a)) ↔ _
  rw [LabelIso.left_inverse]

theorem marked_tower_physical_native_ENTIRE_contents_literal_key
    (contents : MarkedTowerPhysicalNativeContents frame marks ret)
    (key : LevelChildDegreeWord (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) × Fin (frame.vertices.elements.length-1+1)) :
    LevelCanonicalNamedChildSelection (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks))
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) ret.isSome key.1 key.2.val
      ((markedTowerPhysicalNativeNumericContentsLabels frame marks ret colors indexing).forward contents).fst ↔
      levelActualNamedChildInputKey frame.vertices indexing contents.fst=key :=
  (level_named_canonical_graph_selection frame.vertices colors indexing key.1 key.2.val contents.fst).trans
    (level_actual_named_child_input_key_selection frame.vertices indexing contents.fst key).symm

noncomputable def markedTowerPhysicalNativeNumericKeyContentsLabels
    (key : LevelChildDegreeWord (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) × Fin (frame.vertices.elements.length-1+1)) :
    LabelIso
      {contents : MarkedTowerPhysicalNativeContents frame marks ret //
        levelActualNamedChildInputKey frame.vertices indexing contents.fst=key}
      {contents : MarkedTowerNumericNativeContents frame marks ret colors indexing //
        LevelCanonicalNamedChildSelection (frame.vertices.elements.length-1)
          (selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks))
          (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) ret.isSome key.1 key.2.val contents.fst} :=
  markedSubtypeLabels (markedTowerPhysicalNativeNumericContentsLabels frame marks ret colors indexing) _ _
    (fun contents => marked_tower_physical_native_ENTIRE_contents_literal_key frame marks ret colors indexing contents key)

end OrderedNativePhysicalContents

section ActualRecursiveNativeNumericContents
variable {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
  {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
variable (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
  MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
variable (native : MarkedTowerPhysicalTreeNativeLevels (.node frame sources children) marks ret)

noncomputable def markedTowerPhysicalActualNativeOuter :
    MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) := by
  refine ⟨frame.outer.val,?_,?_,native.1.strong,native.1.flat,native.1.loopless,?_,native.1.physical⟩
  · intro q member
    exact native.1.seedNonroot q ((marked_tower_physical_ALL_native_slot_union frame marks q).mp member)
  · intro q returned
    have proper := native.1.properReturn q returned
    exact ⟨proper.1,fun member => proper.2 ((marked_tower_physical_ALL_native_slot_union frame marks q).mp member)⟩
  · intro q member
    exact native.1.marked q ((marked_tower_physical_ALL_native_slot_union frame marks q).mp member)

noncomputable def markedTowerPhysicalActualNativeContents :
    MarkedTowerPhysicalNativeContents frame marks (ret.map frame.owner) :=
  ⟨markedTowerPhysicalActualNativeOuter frame marks ret sources children native,sources,
    fun q => children q.val q.property⟩

theorem marked_tower_physical_actual_native_ENTIRE_contents_code :
    markedTowerPhysicalNativeContentsCode frame marks (ret.map frame.owner)
      (markedTowerPhysicalActualNativeContents frame marks ret sources children native)=.node frame sources children := by
  rfl

noncomputable def markedTowerPhysicalActualNativeChildIndexing :
    LabelIso (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
      {q : frame.quotient // markedTowerPhysicalChildSlots frame q} :=
  (finLabelIso (subtypeListing_length frame.vertices (markedTowerPhysicalChildSlots frame))).symm.trans
    (listingLabelIso (subtypeListing frame.vertices (markedTowerPhysicalChildSlots frame))).symm

noncomputable def markedTowerPhysicalActualNativeNumericContents :=
  (markedTowerPhysicalNativeNumericContentsLabels frame marks (ret.map frame.owner)
    (marked_tower_physical_actual_native_slot_color_spec frame marks (ret.map frame.owner) native.1)
    (markedTowerPhysicalActualNativeChildIndexing frame)).forward
    (markedTowerPhysicalActualNativeContents frame marks ret sources children native)

theorem marked_tower_physical_actual_native_ENTIRE_numeric_code_recovery :
    markedTowerNumericNativeContentsCode frame marks (ret.map frame.owner)
      (marked_tower_physical_actual_native_slot_color_spec frame marks (ret.map frame.owner) native.1)
      (markedTowerPhysicalActualNativeChildIndexing frame)
      (markedTowerPhysicalActualNativeNumericContents frame marks ret sources children native)=.node frame sources children :=
  (marked_tower_physical_native_ENTIRE_contents_code_roundtrip frame marks (ret.map frame.owner)
    (marked_tower_physical_actual_native_slot_color_spec frame marks (ret.map frame.owner) native.1)
    (markedTowerPhysicalActualNativeChildIndexing frame)
    (markedTowerPhysicalActualNativeContents frame marks ret sources children native)).trans
      (marked_tower_physical_actual_native_ENTIRE_contents_code frame marks ret sources children native)

end ActualRecursiveNativeNumericContents


/-! The manuscript sing population includes the optional physical return;
ordinary fillers exclude it. Both counts come from actual quotient vertices. -/
def MarkedTowerPhysicalUnmarkedOwnSlots {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (q : frame.quotient) : Prop :=
  q≠frame.root ∧ ¬ markedTowerPhysicalSingletonSlots frame marks q ∧ ¬ markedTowerPhysicalChildSlots frame q

theorem marked_tower_physical_native_ENTIRE_own_singleton_slots
    {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (q : frame.quotient)
    (own : MarkedTowerPhysicalUnmarkedOwnSlots frame marks q) :
    (∀ a,frame.owner a=q → a=frame.entry q) ∧ ¬ marks (frame.entry q) := by
  have notFat : ¬ MarkedTowerPhysicalCellFat frame q := fun fat => own.2.2 ⟨own.1,fat⟩
  refine ⟨?_,?_⟩
  · intro a member
    exact Classical.byContradiction (fun different => notFat ⟨a,frame.entry q,member,frame.entryIn q,different⟩)
  · intro marked
    exact own.2.1 ⟨own.1,⟨frame.entry q,marked,frame.entryIn q⟩,notFat⟩

theorem marked_tower_physical_native_ENTIRE_sing_return_budget
    {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option frame.quotient)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) ret) :
    selectionSize frame.vertices.elements (MarkedTowerPhysicalUnmarkedOwnSlots frame marks)=
      bitValue ret.isSome + selectionSize frame.vertices.elements
        (LevelOrdinaryFiller frame.root (markedTowerPhysicalSingletonSlots frame marks) (markedTowerPhysicalChildSlots frame) ret) := by
  have split := selection_size_test_partition frame.vertices.elements
    (MarkedTowerPhysicalUnmarkedOwnSlots frame marks) (fun q => ret=some q)
  have returned : (fun q => ret=some q ∧ MarkedTowerPhysicalUnmarkedOwnSlots frame marks q)=(fun q => ret=some q) := by
    funext q
    apply propext
    constructor
    · exact And.left
    · intro same
      have proper := colors.properReturn q same
      exact ⟨same,proper.1,proper.2⟩
  have filler : (fun q => ¬ ret=some q ∧ MarkedTowerPhysicalUnmarkedOwnSlots frame marks q)=
      LevelOrdinaryFiller frame.root (markedTowerPhysicalSingletonSlots frame marks) (markedTowerPhysicalChildSlots frame) ret := by
    funext q
    apply propext
    exact ⟨fun member => ⟨member.2.1,member.2.2.1,member.2.2.2,member.1⟩,
      fun member => ⟨member.2.2.2,member.1,member.2.1,member.2.2.1⟩⟩
  rw [returned,filler,level_optional_return_label_count] at split
  exact split.trans (Nat.add_comm _ _)

theorem marked_tower_physical_native_ENTIRE_literal_own_level_budget
    {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option frame.quotient)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) ret) :
    frame.vertices.elements.length=1+
      selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks)+
      selectionSize frame.vertices.elements (MarkedTowerPhysicalUnmarkedOwnSlots frame marks)+
      selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame) := by
  have positive := finite_listing_positive frame.vertices frame.root
  have budget := level_marked_input_label_budget frame.vertices colors
  have sing := marked_tower_physical_native_ENTIRE_sing_return_budget frame marks ret colors
  omega

structure MarkedTowerPhysicalNativeNumericNodeWitness {C : Type u}
    (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q))) where
  native : MarkedTowerPhysicalTreeNativeLevels (.node frame sources children) marks ret
  indexing : LabelIso (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
    {q : frame.quotient // markedTowerPhysicalChildSlots frame q}
  numeric : MarkedTowerNumericNativeContents frame marks (ret.map frame.owner)
    (marked_tower_physical_actual_native_slot_color_spec frame marks (ret.map frame.owner) native.1) indexing
  forward : (markedTowerPhysicalNativeNumericContentsLabels frame marks (ret.map frame.owner)
      (marked_tower_physical_actual_native_slot_color_spec frame marks (ret.map frame.owner) native.1) indexing).forward
      (markedTowerPhysicalActualNativeContents frame marks ret sources children native)=numeric
  backward : (markedTowerPhysicalNativeNumericContentsLabels frame marks (ret.map frame.owner)
      (marked_tower_physical_actual_native_slot_color_spec frame marks (ret.map frame.owner) native.1) indexing).backward numeric=
      markedTowerPhysicalActualNativeContents frame marks ret sources children native
  code : markedTowerNumericNativeContentsCode frame marks (ret.map frame.owner)
      (marked_tower_physical_actual_native_slot_color_spec frame marks (ret.map frame.owner) native.1) indexing numeric=
      .node frame sources children
  key : LevelCanonicalNamedChildSelection (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks))
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) (ret.map frame.owner).isSome
      (levelActualNamedChildInputKey frame.vertices indexing
        (markedTowerPhysicalActualNativeOuter frame marks ret sources children native)).1
      (levelActualNamedChildInputKey frame.vertices indexing
        (markedTowerPhysicalActualNativeOuter frame marks ret sources children native)).2.val numeric.fst
  ownBudget : frame.vertices.elements.length=1+
    selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks)+
    selectionSize frame.vertices.elements (MarkedTowerPhysicalUnmarkedOwnSlots frame marks)+
    selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)
  singReturnBudget : selectionSize frame.vertices.elements (MarkedTowerPhysicalUnmarkedOwnSlots frame marks)=
    bitValue (ret.map frame.owner).isSome + selectionSize frame.vertices.elements
      (LevelOrdinaryFiller frame.root (markedTowerPhysicalSingletonSlots frame marks)
        (markedTowerPhysicalChildSlots frame) (ret.map frame.owner))
  children : ∀ i,numeric.snd.2 i=children (indexing.forward i).val (indexing.forward i).property.2

noncomputable def markedTowerPhysicalActualNativeNumericNodeWitness
    {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (native : MarkedTowerPhysicalTreeNativeLevels (.node frame sources children) marks ret)
    (indexing : LabelIso (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
      {q : frame.quotient // markedTowerPhysicalChildSlots frame q}) :
    MarkedTowerPhysicalNativeNumericNodeWitness frame marks ret sources children := by
  let colors := marked_tower_physical_actual_native_slot_color_spec frame marks (ret.map frame.owner) native.1
  let physical := markedTowerPhysicalActualNativeContents frame marks ret sources children native
  let labels := markedTowerPhysicalNativeNumericContentsLabels frame marks (ret.map frame.owner) colors indexing
  let numeric := labels.forward physical
  refine ⟨native,indexing,numeric,rfl,labels.left_inverse physical,?_,?_,
    marked_tower_physical_native_ENTIRE_literal_own_level_budget frame marks (ret.map frame.owner) colors,
    marked_tower_physical_native_ENTIRE_sing_return_budget frame marks (ret.map frame.owner) colors,
    fun _ => rfl⟩
  · exact (marked_tower_physical_native_ENTIRE_contents_code_roundtrip frame marks (ret.map frame.owner) colors indexing physical).trans
      (marked_tower_physical_actual_native_ENTIRE_contents_code frame marks ret sources children native)
  · exact (marked_tower_physical_native_ENTIRE_contents_literal_key frame marks (ret.map frame.owner) colors indexing physical
      (levelActualNamedChildInputKey frame.vertices indexing physical.fst)).mpr rfl

noncomputable def MarkedTowerPhysicalTreeNumericNativeRepresentation {C : Type u} :
    MarkedTowerPhysicalTreeCode C → (C → Prop) → Option C → Prop
  | .node frame sources children => fun marks ret =>
    Nonempty (MarkedTowerPhysicalNativeNumericNodeWitness frame marks ret sources children) ∧
    ∀ q fat,MarkedTowerPhysicalTreeNumericNativeRepresentation (children q fat)
      (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)
      (some none)

theorem marked_tower_physical_ENTIRE_actual_recursive_native_numeric_contents
    {C : Type u} (code : MarkedTowerPhysicalTreeCode C) (marks : C → Prop) (ret : Option C)
    (native : MarkedTowerPhysicalTreeNativeLevels code marks ret) :
    MarkedTowerPhysicalTreeNumericNativeRepresentation code marks ret := by
  induction code with
  | node frame sources children ih =>
    refine ⟨⟨markedTowerPhysicalActualNativeNumericNodeWitness frame marks ret sources children native
      (markedTowerPhysicalActualNativeChildIndexing frame)⟩,?_⟩
    intro q fat
    exact ih q fat _ _ (native.2 q fat)

theorem marked_tower_allocated_actual_ENTIRE_independent_decoration_recursive_numeric_contents
    (state : MarkedStrongState.{u})
    (allocation : MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (decoration : MarkedTowerAllocatedIndependentTreeDecoration state allocation) :
    MarkedTowerPhysicalTreeNumericNativeRepresentation
      (markedTowerAllocatedIndependentDecorationCode state allocation decoration)
      (markedTowerCanonicalAllocatedState state allocation).marks none :=
  marked_tower_physical_ENTIRE_actual_recursive_native_numeric_contents _ _ _
    (marked_tower_allocated_actual_ENTIRE_independent_decoration_native_levels state allocation accepted decoration)

/-! Independent complete contents satisfy native conditions exactly when their
actual returned children do. No SOURCE graph index supplies this predicate. -/
theorem marked_tower_physical_native_ENTIRE_mark_predicate_transport
    {C : Type u} (code : MarkedTowerPhysicalTreeCode C) (P Q : C → Prop) (ret : Option C)
    (same : ∀ v,P v ↔ Q v) :
    MarkedTowerPhysicalTreeNativeLevels code P ret ↔ MarkedTowerPhysicalTreeNativeLevels code Q ret :=
  Iff.of_eq (congrArg (fun marks => MarkedTowerPhysicalTreeNativeLevels code marks ret)
    (funext (fun v => propext (same v))))

section IndependentRecursiveNativeContents
variable {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
  (markedTowerPhysicalChildSlots frame) (ret.map frame.owner))
variable (indexing : LabelIso (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
  {q : frame.quotient // markedTowerPhysicalChildSlots frame q})

def MarkedTowerPhysicalNativeRecursiveContents
    (contents : MarkedTowerPhysicalNativeContents frame marks (ret.map frame.owner)) : Prop :=
  ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
    MarkedTowerPhysicalTreeNativeLevels (contents.snd.2 q)
      (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q.val,frame.entryIn q.val⟩)
      (some none)

def MarkedTowerNumericNativeRecursiveContents
    (contents : MarkedTowerNumericNativeContents frame marks (ret.map frame.owner) colors indexing) : Prop :=
  ∀ i,MarkedTowerPhysicalTreeNativeLevels (contents.snd.2 i)
    (fun v => match v with | none => False | some a => marks a.val ∧
      a≠⟨frame.entry (indexing.forward i).val,frame.entryIn (indexing.forward i).val⟩)
    (some none)

theorem marked_tower_physical_native_ENTIRE_independent_contents_recursive_iff
    (contents : MarkedTowerPhysicalNativeContents frame marks (ret.map frame.owner)) :
    MarkedTowerPhysicalTreeNativeLevels
      (markedTowerPhysicalNativeContentsCode frame marks (ret.map frame.owner) contents) marks ret ↔
      MarkedTowerPhysicalNativeRecursiveContents frame marks ret contents := by
  have seeds : (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q)=
      (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q)) :=
    funext (fun q => propext (marked_tower_physical_ALL_native_slot_union frame marks q))
  let relation : frame.quotient → frame.quotient → Prop := contents.fst.val
  have outer : LevelMarkedFlatSpec relation frame.root
      (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q))
      (ret.map frame.owner) := seeds ▸ contents.fst.property
  change LevelMarkedFlatSpec contents.fst.val frame.root _ (ret.map frame.owner) ∧
      (∀ q fat,MarkedTowerPhysicalTreeNativeLevels (contents.snd.2 ⟨q,fat⟩) _ (some none)) ↔ _
  constructor
  · intro native q
    rcases q with ⟨q,fat⟩
    have child := native.2 q fat
    refine (marked_tower_physical_native_ENTIRE_mark_predicate_transport _ _ _ _ ?_).mp child
    intro v
    cases v <;> rfl
  · intro children
    refine ⟨outer,?_⟩
    intro q fat
    have child := children ⟨q,fat⟩
    refine (marked_tower_physical_native_ENTIRE_mark_predicate_transport _ _ _ _ ?_).mp child
    intro v
    cases v <;> rfl

theorem marked_tower_physical_native_ENTIRE_independent_numeric_recursive_iff
    (contents : MarkedTowerPhysicalNativeContents frame marks (ret.map frame.owner)) :
    MarkedTowerNumericNativeRecursiveContents frame marks ret colors indexing
      ((markedTowerPhysicalNativeNumericContentsLabels frame marks (ret.map frame.owner) colors indexing).forward contents) ↔
      MarkedTowerPhysicalNativeRecursiveContents frame marks ret contents := by
  let fatLabels := markedTowerPhysicalNativeFatChildIndexLabels frame indexing
  change (∀ i,MarkedTowerPhysicalTreeNativeLevels (contents.snd.2 (fatLabels.forward i)) _ (some none)) ↔ _
  constructor
  · intro all q
    let childMarks : (r : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q}) →
        Option (SelfcoreTowerCell frame.owner r.val) → Prop := fun r v =>
      match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry r.val,frame.entryIn r.val⟩
    have child := all (fatLabels.backward q)
    have transported : MarkedTowerPhysicalTreeNativeLevels
        (contents.snd.2 (fatLabels.forward (fatLabels.backward q)))
        (childMarks (fatLabels.forward (fatLabels.backward q))) (some none) := by
      refine (marked_tower_physical_native_ENTIRE_mark_predicate_transport _ _ _ _ ?_).mp child
      intro v
      cases v <;> rfl
    rw [fatLabels.right_inverse] at transported
    refine (marked_tower_physical_native_ENTIRE_mark_predicate_transport _ _ _ _ ?_).mp transported
    intro v
    cases v <;> rfl
  · intro all i
    have child := all (fatLabels.forward i)
    refine (marked_tower_physical_native_ENTIRE_mark_predicate_transport _ _ _ _ ?_).mp child
    intro v
    cases v <;> rfl

noncomputable def markedTowerPhysicalNativeRecursiveNumericContentsLabels :
    LabelIso
      {contents : MarkedTowerPhysicalNativeContents frame marks (ret.map frame.owner) //
        MarkedTowerPhysicalNativeRecursiveContents frame marks ret contents}
      {contents : MarkedTowerNumericNativeContents frame marks (ret.map frame.owner) colors indexing //
        MarkedTowerNumericNativeRecursiveContents frame marks ret colors indexing contents} :=
  markedSubtypeLabels (markedTowerPhysicalNativeNumericContentsLabels frame marks (ret.map frame.owner) colors indexing) _ _
    (fun contents => marked_tower_physical_native_ENTIRE_independent_numeric_recursive_iff frame marks ret colors indexing contents)

theorem marked_tower_physical_native_ENTIRE_independent_numeric_code_native_iff
    (contents : MarkedTowerNumericNativeContents frame marks (ret.map frame.owner) colors indexing) :
    MarkedTowerPhysicalTreeNativeLevels
      (markedTowerNumericNativeContentsCode frame marks (ret.map frame.owner) colors indexing contents) marks ret ↔
      MarkedTowerNumericNativeRecursiveContents frame marks ret colors indexing contents := by
  let labels := markedTowerPhysicalNativeNumericContentsLabels frame marks (ret.map frame.owner) colors indexing
  have physical := marked_tower_physical_native_ENTIRE_independent_contents_recursive_iff frame marks ret (labels.backward contents)
  have numeric := marked_tower_physical_native_ENTIRE_independent_numeric_recursive_iff frame marks ret colors indexing (labels.backward contents)
  rw [labels.right_inverse] at numeric
  exact physical.trans numeric.symm

noncomputable def markedTowerPhysicalNativeRecursiveNumericKeyContentsLabels
    (key : LevelChildDegreeWord (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) ×
      Fin (frame.vertices.elements.length-1+1)) :
    LabelIso
      {contents : {contents : MarkedTowerPhysicalNativeContents frame marks (ret.map frame.owner) //
          MarkedTowerPhysicalNativeRecursiveContents frame marks ret contents} //
        levelActualNamedChildInputKey frame.vertices indexing contents.val.fst=key}
      {contents : {contents : MarkedTowerNumericNativeContents frame marks (ret.map frame.owner) colors indexing //
          MarkedTowerNumericNativeRecursiveContents frame marks ret colors indexing contents} //
        LevelCanonicalNamedChildSelection (frame.vertices.elements.length-1)
          (selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks))
          (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))
          (ret.map frame.owner).isSome key.1 key.2.val contents.val.fst} :=
  markedSubtypeLabels (markedTowerPhysicalNativeRecursiveNumericContentsLabels frame marks ret colors indexing) _ _
    (fun contents => marked_tower_physical_native_ENTIRE_contents_literal_key frame marks
      (ret.map frame.owner) colors indexing contents.val key)

end IndependentRecursiveNativeContents

theorem marked_ENTIRE_original_joint_core_NORMALIZED_recursive_native_numeric_contents
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    MarkedTowerPhysicalTreeNumericNativeRepresentation
      (markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted) state.marks none :=
  marked_tower_physical_ENTIRE_actual_recursive_native_numeric_contents _ _ _
    (marked_ENTIRE_original_joint_core_NORMALIZED_actual_native_levels state loopless accepted)

theorem marked_tower_independent_ENTIRE_numeric_contents_recursive_representation
    {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (ret.map frame.owner))
    (indexing : LabelIso (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
      {q : frame.quotient // markedTowerPhysicalChildSlots frame q})
    (contents : MarkedTowerNumericNativeContents frame marks (ret.map frame.owner) colors indexing)
    (native : MarkedTowerNumericNativeRecursiveContents frame marks ret colors indexing contents) :
    MarkedTowerPhysicalTreeNumericNativeRepresentation
      (markedTowerNumericNativeContentsCode frame marks (ret.map frame.owner) colors indexing contents) marks ret :=
  marked_tower_physical_ENTIRE_actual_recursive_native_numeric_contents _ _ _
    ((marked_tower_physical_native_ENTIRE_independent_numeric_code_native_iff
      frame marks ret colors indexing contents).mpr native)

end ReducibleFlow.Formal


/-! Actual naming-conditioned numeric owners and complete native getters.
The original own-level convention fixes all non-child names; all source rows
and genuine returned-child graphs survive complete recursive coordinates. -/
namespace ReducibleFlow.Formal
open Classical
universe u

theorem marked_tower_physical_identity_ENTIRE_native_slot_colors
    {C : Type u} {first second : MarkedTowerPhysicalLevelFrame C}
    (coords : MarkedTowerPhysicalFrameCoordinates ⟨id,id,fun _ => rfl,fun _ => rfl⟩ first second)
    (marks otherMarks : C → Prop) (same : ∀ a,otherMarks a ↔ marks a) (q : first.quotient) :
    (markedTowerPhysicalSingletonSlots second otherMarks (coords.quotient.forward q) ↔
      markedTowerPhysicalSingletonSlots first marks q) ∧
    (markedTowerPhysicalChildSlots second (coords.quotient.forward q) ↔ markedTowerPhysicalChildSlots first q) := by
  have proper : coords.quotient.forward q≠second.root ↔ q≠first.root := by
    rw [←coords.root]
    exact not_congr ⟨label_iso_injective coords.quotient,congrArg coords.quotient.forward⟩
  have fat := marked_tower_physical_matched_ALL_fat_cells coords q
  have marked : (∃ a,otherMarks a ∧ second.owner a=coords.quotient.forward q) ↔
      (∃ a,marks a ∧ first.owner a=q) := by
    constructor
    · rintro ⟨a,mark,owner⟩
      exact ⟨a,(same a).mp mark,label_iso_injective coords.quotient ((coords.owner a).trans owner)⟩
    · rintro ⟨a,mark,owner⟩
      exact ⟨a,(same a).mpr mark,(coords.owner a).symm.trans (congrArg coords.quotient.forward owner)⟩
  exact ⟨and_congr proper (and_congr marked (not_congr fat.symm)),and_congr proper fat.symm⟩


theorem marked_tower_physical_ENTIRE_no_return_slot_colors {C : Type u}
    (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) :
    LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) none :=
  ⟨fun _ member => member.1,fun _ member => member.1,
    fun _ single child => single.2.2 child.2,fun _ same => by cases same⟩

noncomputable def markedTowerOriginalNativeNumericNameLabels (state : MarkedStrongState.{u}) :=
  markedTowerPhysicalNativeNumericSlots (markedTowerOriginalPhysicalLevelFrame state) state.marks none
    (marked_tower_physical_ENTIRE_no_return_slot_colors _ _) (markedTowerPhysicalActualNativeChildIndexing _)

section ActualNumericOwnerFiber
variable (state : MarkedStrongState.{u})
variable (allocation : MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks)

abbrev MarkedTowerOriginalNumericName :=
  LevelNumericInputVertex ((markedLevelVertices state).elements.length-1)
    (selectionSize (markedLevelVertices state).elements (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame state) state.marks))
    (selectionSize (markedLevelVertices state).elements (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state))) false

def MarkedTowerAllocatedActualNumericOwnerFiber :=
  {owner : state.carrier → MarkedTowerOriginalNumericName state //
    owner (markedTowerCanonicalAllocatedState state allocation).header=
      (markedTowerOriginalNativeNumericNameLabels state).forward (markedLevelLabel state state.header) ∧
    (∀ a b,owner a=owner b ↔ markedLevelLabel (markedTowerCanonicalAllocatedState state allocation) a=
      markedLevelLabel (markedTowerCanonicalAllocatedState state allocation) b) ∧
    (∀ n,∃ a,owner a=n) ∧
    ∀ q,¬ markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) q →
      owner (allocation.entry q)=(markedTowerOriginalNativeNumericNameLabels state).forward q}

noncomputable def markedTowerAllocatedActualNumericOwnerFiberLabels :
    LabelIso (MarkedTowerAllocatedActualChildNameFiber state allocation)
      (MarkedTowerAllocatedActualNumericOwnerFiber state allocation) where
  forward naming := ⟨fun a => (markedTowerOriginalNativeNumericNameLabels state).forward (naming.val a),by
    refine ⟨congrArg _ naming.property.1,?_,?_,?_⟩
    · intro a b
      exact (⟨label_iso_injective (markedTowerOriginalNativeNumericNameLabels state),congrArg _⟩ :
        _ ↔ naming.val a=naming.val b).trans (naming.property.2.1 a b)
    · intro n
      obtain ⟨a,ha⟩ := naming.property.2.2.1 ((markedTowerOriginalNativeNumericNameLabels state).backward n)
      exact ⟨a,(congrArg _ ha).trans ((markedTowerOriginalNativeNumericNameLabels state).right_inverse n)⟩
    · intro q own
      exact congrArg _ (naming.property.2.2.2 q own)⟩
  backward naming := ⟨fun a => (markedTowerOriginalNativeNumericNameLabels state).backward (naming.val a),by
    refine ⟨(congrArg _ naming.property.1).trans ((markedTowerOriginalNativeNumericNameLabels state).left_inverse _),?_,?_,?_⟩
    · intro a b
      exact (⟨label_iso_injective (markedTowerOriginalNativeNumericNameLabels state).symm,congrArg _⟩ :
        _ ↔ naming.val a=naming.val b).trans (naming.property.2.1 a b)
    · intro q
      obtain ⟨a,ha⟩ := naming.property.2.2.1 ((markedTowerOriginalNativeNumericNameLabels state).forward q)
      exact ⟨a,(congrArg _ ha).trans ((markedTowerOriginalNativeNumericNameLabels state).left_inverse q)⟩
    · intro q own
      exact (congrArg _ (naming.property.2.2.2 q own)).trans
        ((markedTowerOriginalNativeNumericNameLabels state).left_inverse q)⟩
  left_inverse naming := Subtype.ext (funext (fun a => (markedTowerOriginalNativeNumericNameLabels state).left_inverse (naming.val a)))
  right_inverse naming := Subtype.ext (funext (fun a => (markedTowerOriginalNativeNumericNameLabels state).right_inverse (naming.val a)))

noncomputable def markedTowerAllocatedActualNumericOwnerFiberListing :
    FiniteListing (MarkedTowerAllocatedActualNumericOwnerFiber state allocation) :=
  selfcoreOrderedListingRelabel (markedTowerAllocatedActualChildNameFiberListing state allocation)
    (markedTowerAllocatedActualNumericOwnerFiberLabels state allocation)

theorem marked_tower_allocated_actual_ENTIRE_numeric_owner_fiber_J_factorial :
    finiteCardinality ⟨markedTowerAllocatedActualNumericOwnerFiberListing state allocation⟩=
      Factorial (selectionSize (markedLevelVertices state).elements
        (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state))) := by
  let labels := markedTowerAllocatedActualNumericOwnerFiberLabels state allocation
  exact (cardinality_bijection ⟨markedTowerAllocatedActualNumericOwnerFiberListing state allocation⟩
    ⟨markedTowerAllocatedActualChildNameFiberListing state allocation⟩ labels.backward labels.forward
    labels.right_inverse labels.left_inverse).trans
    (marked_tower_allocated_actual_ENTIRE_child_name_fiber_J_factorial state allocation)

noncomputable def markedTowerAllocatedCompleteDecorationNumericOwnerLabels
    (loopless : Loopless state.relation) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    LabelIso (MarkedTowerAllocatedIndependentDecorationFiber state allocation)
      (MarkedTowerAllocatedActualNumericOwnerFiber state allocation) :=
  (markedTowerAllocatedIndependentDecorationFiberLabels state allocation loopless accepted).trans
    (markedTowerAllocatedActualNumericOwnerFiberLabels state allocation)

end ActualNumericOwnerFiber

section ActualNamedPrimitive
variable (state : MarkedStrongState.{u})
variable (allocation : MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks)
variable (loopless : Loopless state.relation)
variable (decoration : MarkedTowerAllocatedIndependentTreeDecoration state allocation)

noncomputable def markedTowerAllocatedIndependentDecorationAllocatedCoordinates :
    MarkedTowerPhysicalFrameCoordinates ⟨id,id,fun _ => rfl,fun _ => rfl⟩ decoration.frame
      (markedTowerPhysicalAllocatedLevelFrame state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation) := by
  let target := markedTowerCanonicalAllocatedState state allocation
  let actual := markedTowerPhysicalIndependentActualFrameCoordinates target
    (markedTowerCanonicalAllocatedLoopless state allocation loopless)
    decoration.frame decoration.sources decoration.children decoration.body decoration.pins decoration.graph
  let level := markedTowerCanonicalAllocatedLevelLabels state allocation
  refine ⟨actual.quotient.trans level.symm,?_,?_,?_⟩
  · have root := (markedTowerCanonicalAllocationActualFrameCoordinates state allocation).root
    exact (congrArg level.backward actual.root).trans
      ((congrArg level.backward root).symm.trans (level.left_inverse _))
  · intro a
    exact (congrArg level.backward (actual.owner a)).trans
      ((congrArg level.backward (marked_tower_canonical_allocation_ENTIRE_actual_owner state allocation a)).symm.trans
        (level.left_inverse _))
  · intro q
    exact (marked_tower_canonical_allocation_ENTIRE_actual_entry state allocation (level.backward (actual.quotient.forward q))).symm.trans
      ((congrArg (markedLevelEntry target) (level.right_inverse _)).trans (actual.entry q))

noncomputable def markedTowerAllocatedIndependentDecorationNamingPermutation :
    MarkedFixingLabelIso (fun q => ¬ markedTowerPhysicalChildSlots
      (markedTowerPhysicalAllocatedLevelFrame state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation) q) :=
  (markedTowerPhysicalChildSlotNamingIso _).backward
    ((markedTowerAllocatedActualChildNameFiberLabels state allocation).forward
      (markedTowerAllocatedIndependentDecorationNames state allocation loopless decoration))

theorem marked_tower_allocated_actual_ENTIRE_decoration_names_factor (q : decoration.frame.quotient) :
    decoration.names.forward q=
      (markedTowerAllocatedIndependentDecorationNamingPermutation state allocation loopless decoration).val.forward
        ((markedTowerAllocatedIndependentDecorationAllocatedCoordinates state allocation loopless decoration).quotient.forward q) := by
  let coords := markedTowerAllocatedIndependentDecorationAllocatedCoordinates state allocation loopless decoration
  let naming := (markedTowerAllocatedActualChildNameFiberLabels state allocation).forward
    (markedTowerAllocatedIndependentDecorationNames state allocation loopless decoration)
  have owner := marked_tower_physical_quotient_naming_ENTIRE_owner _ naming.val (decoration.frame.entry q)
  change _=decoration.names.forward (decoration.frame.owner (decoration.frame.entry q)) at owner
  exact (congrArg decoration.names.forward (decoration.frame.entryIn q)).symm.trans
    (owner.symm.trans (congrArg (markedTowerAllocatedIndependentDecorationNamingPermutation state allocation loopless decoration).val.forward
      ((coords.owner (decoration.frame.entry q)).symm.trans (congrArg coords.quotient.forward (decoration.frame.entryIn q)))))

include loopless in
theorem marked_tower_allocated_actual_ENTIRE_decoration_named_child_slots (q : decoration.frame.quotient) :
    markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) (decoration.names.forward q) ↔
      markedTowerPhysicalChildSlots decoration.frame q := by
  let allocated := markedTowerPhysicalAllocatedLevelFrame state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation
  let coords := markedTowerAllocatedIndependentDecorationAllocatedCoordinates state allocation loopless decoration
  let perm := markedTowerAllocatedIndependentDecorationNamingPermutation state allocation loopless decoration
  have preserves : ∀ r,markedTowerPhysicalChildSlots allocated (perm.val.forward r) ↔ markedTowerPhysicalChildSlots allocated r := by
    intro r
    constructor
    · intro moved
      apply Classical.byContradiction
      intro absent
      rw [perm.property r absent] at moved
      exact absent moved
    · intro child
      apply Classical.byContradiction
      intro absent
      have fixed := perm.property (perm.val.forward r) absent
      exact absent (Eq.mpr (congrArg (markedTowerPhysicalChildSlots allocated)
        (label_iso_injective perm.val fixed)) child)
  rw [marked_tower_allocated_actual_ENTIRE_decoration_names_factor state allocation loopless decoration]
  exact (marked_tower_physical_ENTIRE_allocated_native_slot_colors state.vertices
    (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation _).2.trans
    ((preserves _).trans (marked_tower_physical_identity_ENTIRE_native_slot_colors coords state.marks state.marks
      (fun _ => Iff.rfl) q).2)

noncomputable def markedTowerAllocatedIndependentDecorationNamedChildLabels :
    LabelIso {q : decoration.frame.quotient // markedTowerPhysicalChildSlots decoration.frame q}
      {q : MarkedLevelVertex state // markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) q} where
  forward q := ⟨decoration.names.forward q.val,
    (marked_tower_allocated_actual_ENTIRE_decoration_named_child_slots state allocation loopless decoration q.val).mpr q.property⟩
  backward q := ⟨decoration.names.backward q.val,by
    have child := (marked_tower_allocated_actual_ENTIRE_decoration_named_child_slots state allocation loopless decoration
      (decoration.names.backward q.val)).mp
    rw [decoration.names.right_inverse] at child
    exact child q.property⟩
  left_inverse q := Subtype.ext (decoration.names.left_inverse q.val)
  right_inverse q := Subtype.ext (decoration.names.right_inverse q.val)


include loopless in
theorem marked_tower_allocated_actual_ENTIRE_decoration_named_singleton_slots
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) (q : decoration.frame.quotient) :
    markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame state) state.marks (decoration.names.forward q) ↔
      markedTowerPhysicalSingletonSlots decoration.frame (markedTowerCanonicalAllocatedState state allocation).marks q := by
  let allocated := markedTowerPhysicalAllocatedLevelFrame state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation
  let coords := markedTowerAllocatedIndependentDecorationAllocatedCoordinates state allocation loopless decoration
  let perm := markedTowerAllocatedIndependentDecorationNamingPermutation state allocation loopless decoration
  let r := coords.quotient.forward q
  have child : markedTowerPhysicalChildSlots allocated (perm.val.forward r) ↔ markedTowerPhysicalChildSlots allocated r := by
    have result := marked_tower_allocated_actual_ENTIRE_decoration_named_child_slots state allocation loopless decoration q
    rw [marked_tower_allocated_actual_ENTIRE_decoration_names_factor state allocation loopless decoration] at result
    exact (marked_tower_physical_ENTIRE_allocated_native_slot_colors state.vertices
      (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation _).2.symm.trans
      (result.trans (marked_tower_physical_identity_ENTIRE_native_slot_colors coords state.marks state.marks
        (fun _ => Iff.rfl) q).2.symm)
  have single : markedTowerPhysicalSingletonSlots allocated state.marks (perm.val.forward r) ↔
      markedTowerPhysicalSingletonSlots allocated state.marks r := by
    by_cases fat : markedTowerPhysicalChildSlots allocated r
    · exact ⟨fun marked => False.elim (marked.2.2 ((child.mpr fat).2)),
        fun marked => False.elim (marked.2.2 fat.2)⟩
    · rw [perm.property r fat]
  rw [marked_tower_allocated_actual_ENTIRE_decoration_names_factor state allocation loopless decoration]
  exact (marked_tower_physical_ENTIRE_allocated_native_slot_colors state.vertices
    (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation _).1.trans
    (single.trans (marked_tower_physical_identity_ENTIRE_native_slot_colors coords
      (markedTowerCanonicalAllocatedState state allocation).marks state.marks
      (fun a => (marked_tower_canonical_allocation_ENTIRE_joint_core_header_marks state allocation accepted).2.2.2 a |>.symm) q).1)

noncomputable def markedTowerAllocatedIndependentDecorationNamedOuterLabels
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    LabelIso (MarkedTowerPhysicalNativeOuter decoration.frame
      (markedTowerCanonicalAllocatedState state allocation).marks none)
      (MarkedTowerPhysicalNativeOuter (markedTowerOriginalPhysicalLevelFrame state) state.marks none) :=
  levelMarkedFlatGraphRelabelLabels decoration.frame.vertices (markedLevelVertices state) decoration.names
    decoration.frame.root (markedLevelLabel state state.header)
    (fun q => markedTowerPhysicalSingletonSlots decoration.frame (markedTowerCanonicalAllocatedState state allocation).marks q ∨
      markedTowerPhysicalChildSlots decoration.frame q)
    (fun q => markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame state) state.marks q ∨
      markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) q)
    none none decoration.root
    (fun q => or_congr
      (marked_tower_allocated_actual_ENTIRE_decoration_named_singleton_slots state allocation loopless decoration accepted q)
      (marked_tower_allocated_actual_ENTIRE_decoration_named_child_slots state allocation loopless decoration q)) rfl

noncomputable def markedTowerAllocatedIndependentDecorationNamedOuter
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    MarkedTowerPhysicalNativeOuter (markedTowerOriginalPhysicalLevelFrame state) state.marks none :=
  (markedTowerAllocatedIndependentDecorationNamedOuterLabels state allocation loopless decoration accepted).forward
    (markedTowerPhysicalActualNativeOuter decoration.frame (markedTowerCanonicalAllocatedState state allocation).marks none
      decoration.sources decoration.children
      (marked_tower_allocated_actual_ENTIRE_independent_decoration_native_levels state allocation accepted decoration))

noncomputable def markedTowerAllocatedIndependentDecorationNamedKey
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :=
  levelActualNamedChildInputKey (markedLevelVertices state)
    (markedTowerPhysicalActualNativeChildIndexing (markedTowerOriginalPhysicalLevelFrame state))
    (markedTowerAllocatedIndependentDecorationNamedOuter state allocation loopless decoration accepted)


noncomputable def markedTowerAllocatedIndependentDecorationNumericOuterLabels
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :=
  (markedTowerAllocatedIndependentDecorationNamedOuterLabels state allocation loopless decoration accepted).trans
    (markedTowerPhysicalNativeNumericOuterLabels (markedTowerOriginalPhysicalLevelFrame state) state.marks none
      (marked_tower_physical_ENTIRE_no_return_slot_colors _ _) (markedTowerPhysicalActualNativeChildIndexing _))

noncomputable def markedTowerAllocatedIndependentDecorationNumericOuter
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :=
  (markedTowerPhysicalNativeNumericOuterLabels (markedTowerOriginalPhysicalLevelFrame state) state.marks none
    (marked_tower_physical_ENTIRE_no_return_slot_colors _ _) (markedTowerPhysicalActualNativeChildIndexing _)).forward
    (markedTowerAllocatedIndependentDecorationNamedOuter state allocation loopless decoration accepted)

noncomputable def markedTowerAllocatedIndependentDecorationNumericSlots :=
  decoration.names.trans (markedTowerOriginalNativeNumericNameLabels state)

theorem marked_tower_allocated_actual_ENTIRE_numeric_child_names
    (i : Fin (selectionSize (markedLevelVertices state).elements
      (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state)))) :
    (markedTowerAllocatedIndependentDecorationNumericSlots state allocation decoration).forward
      (decoration.names.backward ((markedTowerPhysicalActualNativeChildIndexing (markedTowerOriginalPhysicalLevelFrame state)).forward i).val)=
      levelNumericChildVertex ((markedLevelVertices state).elements.length-1)
        (selectionSize (markedLevelVertices state).elements
          (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame state) state.marks))
        (selectionSize (markedLevelVertices state).elements
          (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state))) false i := by
  change (markedTowerOriginalNativeNumericNameLabels state).forward
    (decoration.names.forward (decoration.names.backward _))=_
  exact (congrArg (markedTowerOriginalNativeNumericNameLabels state).forward
    (decoration.names.right_inverse _)).trans (level_named_canonical_input_child _ _ _ i)

theorem marked_tower_allocated_actual_ENTIRE_numeric_own_names
    (q : MarkedLevelVertex state) (own : ¬ markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) q) :
    (markedTowerAllocatedIndependentDecorationNumericSlots state allocation decoration).forward
      (decoration.frame.owner (allocation.entry q))=(markedTowerOriginalNativeNumericNameLabels state).forward q :=
  congrArg (markedTowerOriginalNativeNumericNameLabels state).forward (decoration.ownLevel q own)


noncomputable def markedTowerAllocatedIndependentDecorationNumericSourceRow
    (a : state.carrier) (n : MarkedTowerOriginalNumericName state) : Prop :=
  (markedTowerPhysicalTreeLevelData (.node decoration.frame decoration.sources decoration.children)).shots a
    (decoration.frame.entry ((markedTowerAllocatedIndependentDecorationNumericSlots state allocation decoration).backward n))

theorem marked_tower_allocated_actual_ENTIRE_numeric_outer_physical_arcs
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) (q r : decoration.frame.quotient) :
    (markedTowerAllocatedIndependentDecorationNumericOuter state allocation loopless decoration accepted).val
      ((markedTowerAllocatedIndependentDecorationNumericSlots state allocation decoration).forward q)
      ((markedTowerAllocatedIndependentDecorationNumericSlots state allocation decoration).forward r) ↔
        decoration.frame.outer.val q r := by
  exact (transportedRelationIso (markedTowerAllocatedIndependentDecorationNumericSlots state allocation decoration)
    decoration.frame.outer.val).edge_iff q r |>.symm

theorem marked_tower_allocated_actual_ENTIRE_numeric_outer_source_coverage
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) (n m : MarkedTowerOriginalNumericName state) :
    (markedTowerAllocatedIndependentDecorationNumericOuter state allocation loopless decoration accepted).val n m ↔
      ∃ a,(markedTowerAllocatedIndependentDecorationNumericSlots state allocation decoration).forward
        (decoration.frame.owner a)=n ∧
          markedTowerAllocatedIndependentDecorationNumericSourceRow state allocation decoration a m := by
  let labels := markedTowerAllocatedIndependentDecorationNumericSlots state allocation decoration
  have edge := marked_tower_allocated_actual_ENTIRE_numeric_outer_physical_arcs state allocation loopless decoration accepted
    (labels.backward n) (labels.backward m)
  have forward : labels.forward (labels.backward n)=n := labels.right_inverse n
  have target : labels.forward (labels.backward m)=m := labels.right_inverse m
  rw [forward,target] at edge
  exact edge.trans ((marked_tower_physical_level_ALL_outer_source_columns decoration.frame decoration.sources
    decoration.children (labels.backward n) (labels.backward m)).trans (by
      constructor
      · rintro ⟨a,owner,shot⟩
        exact ⟨a,(congrArg labels.forward owner).trans (labels.right_inverse n),shot⟩
      · rintro ⟨a,owner,shot⟩
        exact ⟨a,(congrArg labels.backward owner).symm.trans (labels.left_inverse _)|>.symm,shot⟩))

theorem marked_tower_allocated_actual_ENTIRE_numeric_FULL_named_selection
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    LevelCanonicalNamedChildSelection ((markedLevelVertices state).elements.length-1)
      (selectionSize (markedLevelVertices state).elements
        (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame state) state.marks))
      (selectionSize (markedLevelVertices state).elements
        (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state))) false
      (markedTowerAllocatedIndependentDecorationNamedKey state allocation loopless decoration accepted).1
      (markedTowerAllocatedIndependentDecorationNamedKey state allocation loopless decoration accepted).2.val
      (markedTowerAllocatedIndependentDecorationNumericOuter state allocation loopless decoration accepted) :=
  (level_named_canonical_graph_selection (markedLevelVertices state)
    (marked_tower_physical_ENTIRE_no_return_slot_colors (markedTowerOriginalPhysicalLevelFrame state) state.marks)
    (markedTowerPhysicalActualNativeChildIndexing (markedTowerOriginalPhysicalLevelFrame state))
    (markedTowerAllocatedIndependentDecorationNamedKey state allocation loopless decoration accepted).1
    (markedTowerAllocatedIndependentDecorationNamedKey state allocation loopless decoration accepted).2.val
    (markedTowerAllocatedIndependentDecorationNamedOuter state allocation loopless decoration accepted)).mpr
    ((level_actual_named_child_input_key_selection _ _ _ _).mp rfl)


noncomputable def markedTowerAllocatedIndependentDecorationNumericChildEdges
    (n : MarkedTowerOriginalNumericName state) (a b : Option state.carrier) : Prop :=
  let q := (markedTowerAllocatedIndependentDecorationNumericSlots state allocation decoration).backward n
  ∃ fat : MarkedTowerPhysicalCellFat decoration.frame q,
  ∃ x y : Option (SelfcoreTowerCell decoration.frame.owner q),
    x.map Subtype.val=a ∧ y.map Subtype.val=b ∧
      markedTowerPhysicalTreeRelation (decoration.children q fat) x y


theorem marked_tower_allocated_actual_ENTIRE_numeric_child_graphs_are_actual_returns
    (n : MarkedTowerOriginalNumericName state) (a b : Option state.carrier) :
    markedTowerAllocatedIndependentDecorationNumericChildEdges state allocation decoration n a b ↔
      let q := (markedTowerAllocatedIndependentDecorationNumericSlots state allocation decoration).backward n
      ∃ _fat : MarkedTowerPhysicalCellFat decoration.frame q,
      ∃ x y : Option (SelfcoreTowerCell decoration.frame.owner q),
        x.map Subtype.val=a ∧ y.map Subtype.val=b ∧
          returnRelation (markedTowerCanonicalAllocatedState state allocation).relation
            (fun v => decoration.frame.owner v=q) ⟨decoration.frame.entry q,decoration.frame.entryIn q⟩ x y := by
  let q := (markedTowerAllocatedIndependentDecorationNumericSlots state allocation decoration).backward n
  change (∃ fat : MarkedTowerPhysicalCellFat decoration.frame q,
    ∃ x y : Option (SelfcoreTowerCell decoration.frame.owner q),
      x.map Subtype.val=a ∧ y.map Subtype.val=b ∧ markedTowerPhysicalTreeRelation (decoration.children q fat) x y) ↔ _
  have actual : ∀ fat : MarkedTowerPhysicalCellFat decoration.frame q,
      markedTowerPhysicalTreeRelation (decoration.children q fat)=
        returnRelation (markedTowerCanonicalAllocatedState state allocation).relation
          (fun v => decoration.frame.owner v=q) ⟨decoration.frame.entry q,decoration.frame.entryIn q⟩ := by
    intro fat
    rw [(decoration.faithful q fat).1,decoration.graph]
    rfl
  constructor
  · rintro ⟨fat,x,y,hx,hy,edge⟩
    exact ⟨fat,x,y,hx,hy,Eq.mp (congrFun (congrFun (actual fat) x) y) edge⟩
  · rintro ⟨fat,x,y,hx,hy,edge⟩
    exact ⟨fat,x,y,hx,hy,Eq.mpr (congrFun (congrFun (actual fat) x) y) edge⟩

end ActualNamedPrimitive

section NamedPrimitiveClassStability
variable (state : MarkedStrongState.{u})
variable (allocation : MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks)
variable (loopless : Loopless state.relation) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
variable (first second : MarkedTowerAllocatedIndependentTreeDecoration state allocation)
variable (coordinates : MarkedTowerAllocatedIndependentDecorationCoordinates state allocation first second)

include coordinates in
theorem marked_tower_allocated_actual_ENTIRE_named_outer_class_stability :
    markedTowerAllocatedIndependentDecorationNamedOuter state allocation loopless first accepted=
      markedTowerAllocatedIndependentDecorationNamedOuter state allocation loopless second accepted := by
  obtain ⟨coords,shots,names,outer,_,_⟩ :=
    marked_tower_allocated_actual_ENTIRE_named_recursive_recovery state allocation first second coordinates
  apply Subtype.ext
  funext q r
  apply propext
  change first.frame.outer.val (first.names.backward q) (first.names.backward r) ↔
    second.frame.outer.val (second.names.backward q) (second.names.backward r)
  have align : ∀ q,coords.quotient.forward (first.names.backward q)=second.names.backward q := by
    intro q
    apply label_iso_injective second.names
    exact (names _).trans ((first.names.right_inverse q).trans (second.names.right_inverse q).symm)
  exact (outer _ _).trans (Iff.of_eq ((congrArg (fun t => second.frame.outer.val t (coords.quotient.forward (first.names.backward r))) (align q)).trans
    (congrArg (second.frame.outer.val (second.names.backward q)) (align r))))

include coordinates in
theorem marked_tower_allocated_actual_ENTIRE_FULL_named_key_class_stability :
    markedTowerAllocatedIndependentDecorationNamedKey state allocation loopless first accepted=
      markedTowerAllocatedIndependentDecorationNamedKey state allocation loopless second accepted :=
  congrArg (levelActualNamedChildInputKey (markedLevelVertices state)
    (markedTowerPhysicalActualNativeChildIndexing (markedTowerOriginalPhysicalLevelFrame state)))
    (marked_tower_allocated_actual_ENTIRE_named_outer_class_stability state allocation loopless accepted first second coordinates)


include coordinates in
theorem marked_tower_allocated_actual_ENTIRE_numeric_outer_class_stability :
    markedTowerAllocatedIndependentDecorationNumericOuter state allocation loopless first accepted=
      markedTowerAllocatedIndependentDecorationNumericOuter state allocation loopless second accepted :=
  congrArg (markedTowerPhysicalNativeNumericOuterLabels (markedTowerOriginalPhysicalLevelFrame state) state.marks none
    (marked_tower_physical_ENTIRE_no_return_slot_colors _ _) (markedTowerPhysicalActualNativeChildIndexing _)).forward
    (marked_tower_allocated_actual_ENTIRE_named_outer_class_stability state allocation loopless accepted first second coordinates)

include coordinates in
theorem marked_tower_allocated_actual_ENTIRE_numeric_source_rows_class_stability
    (a : state.carrier) (n : MarkedTowerOriginalNumericName state) :
    markedTowerAllocatedIndependentDecorationNumericSourceRow state allocation first a n ↔
      markedTowerAllocatedIndependentDecorationNumericSourceRow state allocation second a n := by
  obtain ⟨coords,shots,names,_,_,_⟩ :=
    marked_tower_allocated_actual_ENTIRE_named_recursive_recovery state allocation first second coordinates
  let q := (markedTowerAllocatedIndependentDecorationNumericSlots state allocation first).backward n
  have align : coords.quotient.forward q=
      (markedTowerAllocatedIndependentDecorationNumericSlots state allocation second).backward n := by
    apply label_iso_injective second.names
    exact (names q).trans ((first.names.right_inverse _).trans (second.names.right_inverse _).symm)
  have entry := (congrArg second.frame.entry align).symm.trans (coords.entry q)
  change _ ↔ (markedTowerPhysicalTreeLevelData (.node second.frame second.sources second.children)).shots a _
  exact (shots a (first.frame.entry q)).trans
    (Iff.of_eq (congrArg (fun b => (markedTowerPhysicalTreeLevelData (.node second.frame second.sources second.children)).shots a b) entry.symm))

include coordinates in
theorem marked_tower_allocated_actual_ENTIRE_named_numeric_recursive_contents_recovery :
    markedTowerAllocatedIndependentDecorationNumericOuter state allocation loopless first accepted=
      markedTowerAllocatedIndependentDecorationNumericOuter state allocation loopless second accepted ∧
    markedTowerAllocatedIndependentDecorationNamedKey state allocation loopless first accepted=
      markedTowerAllocatedIndependentDecorationNamedKey state allocation loopless second accepted ∧
    (∀ a n,markedTowerAllocatedIndependentDecorationNumericSourceRow state allocation first a n ↔
      markedTowerAllocatedIndependentDecorationNumericSourceRow state allocation second a n) ∧
    ∃ coords : MarkedTowerPhysicalFrameCoordinates ⟨id,id,fun _ => rfl,fun _ => rfl⟩ first.frame second.frame,
    ∃ shots : (∀ a b,(markedTowerPhysicalTreeLevelData (.node first.frame first.sources first.children)).shots a b ↔
      (markedTowerPhysicalTreeLevelData (.node second.frame second.sources second.children)).shots a b),
      (∀ q,(markedTowerAllocatedIndependentDecorationNumericSlots state allocation second).forward (coords.quotient.forward q)=
        (markedTowerAllocatedIndependentDecorationNumericSlots state allocation first).forward q) ∧
      (∀ arc : SelfcoreTowerArc first.frame.outer.val,∀ a : SelfcoreTowerCell first.frame.owner arc.val.1,
        (first.sources arc).val a ↔
          (second.sources (markedTowerPhysicalMatchedArc first.frame first.sources first.children
            second.frame second.sources second.children coords shots arc)).val
            ((markedTowerPhysicalMatchedCellLabels coords arc.val.1).forward a)) ∧
      (∀ q fat,∃ otherFat : MarkedTowerPhysicalCellFat second.frame (coords.quotient.forward q),
        MarkedTowerPhysicalTreeCodeCoordinates (first.children q fat)
          (second.children (coords.quotient.forward q) otherFat)
          (protectedOptionLabels (markedTowerPhysicalMatchedCellLabels coords q))) := by
  obtain ⟨coords,shots,names,_,sources,children⟩ :=
    marked_tower_allocated_actual_ENTIRE_named_recursive_recovery state allocation first second coordinates
  exact ⟨marked_tower_allocated_actual_ENTIRE_numeric_outer_class_stability state allocation loopless accepted first second coordinates,
    marked_tower_allocated_actual_ENTIRE_FULL_named_key_class_stability state allocation loopless accepted first second coordinates,
    marked_tower_allocated_actual_ENTIRE_numeric_source_rows_class_stability state allocation first second coordinates,
    coords,shots,fun q => congrArg (markedTowerOriginalNativeNumericNameLabels state).forward (names q),sources,children⟩


include coordinates in
theorem marked_tower_allocated_actual_ENTIRE_numeric_child_edges_class_forward
    (n : MarkedTowerOriginalNumericName state) (a b : Option state.carrier)
    (edge : markedTowerAllocatedIndependentDecorationNumericChildEdges state allocation first n a b) :
    markedTowerAllocatedIndependentDecorationNumericChildEdges state allocation second n a b := by
  obtain ⟨coords,shots,names,_,_,children⟩ :=
    marked_tower_allocated_actual_ENTIRE_named_recursive_recovery state allocation first second coordinates
  let q := (markedTowerAllocatedIndependentDecorationNumericSlots state allocation first).backward n
  have align : coords.quotient.forward q=
      (markedTowerAllocatedIndependentDecorationNumericSlots state allocation second).backward n := by
    apply label_iso_injective second.names
    exact (names q).trans ((first.names.right_inverse _).trans (second.names.right_inverse _).symm)
  change ∃ fat : MarkedTowerPhysicalCellFat first.frame q,
    ∃ x y : Option (SelfcoreTowerCell first.frame.owner q),
      x.map Subtype.val=a ∧ y.map Subtype.val=b ∧ markedTowerPhysicalTreeRelation (first.children q fat) x y at edge
  obtain ⟨fat,x,y,hx,hy,edge⟩ := edge
  obtain ⟨otherFat,child⟩ := children q fat
  let labels := protectedOptionLabels (markedTowerPhysicalMatchedCellLabels coords q)
  have retained : ∀ v : Option (SelfcoreTowerCell first.frame.owner q),
      (labels.forward v).map Subtype.val=v.map Subtype.val := by
    intro v
    cases v <;> rfl
  have relation := marked_tower_physical_recursive_code_coordinates_ENTIRE_graph
    (first.children q fat) (second.children (coords.quotient.forward q) otherFat) labels child
  change ∃ fat : MarkedTowerPhysicalCellFat second.frame
    ((markedTowerAllocatedIndependentDecorationNumericSlots state allocation second).backward n),
    ∃ x y : Option (SelfcoreTowerCell second.frame.owner
      ((markedTowerAllocatedIndependentDecorationNumericSlots state allocation second).backward n)),
      x.map Subtype.val=a ∧ y.map Subtype.val=b ∧ markedTowerPhysicalTreeRelation
        (second.children ((markedTowerAllocatedIndependentDecorationNumericSlots state allocation second).backward n) fat) x y
  rw [←align]
  exact ⟨otherFat,labels.forward x,labels.forward y,(retained x).trans hx,(retained y).trans hy,(relation x y).mp edge⟩

include coordinates in
theorem marked_tower_allocated_actual_ENTIRE_numeric_child_edges_class_stability
    (n : MarkedTowerOriginalNumericName state) (a b : Option state.carrier) :
    markedTowerAllocatedIndependentDecorationNumericChildEdges state allocation first n a b ↔
      markedTowerAllocatedIndependentDecorationNumericChildEdges state allocation second n a b :=
  ⟨marked_tower_allocated_actual_ENTIRE_numeric_child_edges_class_forward state allocation first second coordinates n a b,
    marked_tower_allocated_actual_ENTIRE_numeric_child_edges_class_forward state allocation second first
      ⟨marked_tower_allocated_actual_ENTIRE_independent_decorations_recursive_coordinates state allocation second first,
        fun a => (coordinates.2 a).symm⟩ n a b⟩

include coordinates in
theorem marked_tower_allocated_actual_ENTIRE_numeric_native_getters_class_recovery :
    markedTowerAllocatedIndependentDecorationNumericOuter state allocation loopless first accepted=
      markedTowerAllocatedIndependentDecorationNumericOuter state allocation loopless second accepted ∧
    markedTowerAllocatedIndependentDecorationNamedKey state allocation loopless first accepted=
      markedTowerAllocatedIndependentDecorationNamedKey state allocation loopless second accepted ∧
    (∀ a n,markedTowerAllocatedIndependentDecorationNumericSourceRow state allocation first a n ↔
      markedTowerAllocatedIndependentDecorationNumericSourceRow state allocation second a n) ∧
    (∀ n a b,markedTowerAllocatedIndependentDecorationNumericChildEdges state allocation first n a b ↔
      markedTowerAllocatedIndependentDecorationNumericChildEdges state allocation second n a b) :=
  ⟨marked_tower_allocated_actual_ENTIRE_numeric_outer_class_stability state allocation loopless accepted first second coordinates,
    marked_tower_allocated_actual_ENTIRE_FULL_named_key_class_stability state allocation loopless accepted first second coordinates,
    marked_tower_allocated_actual_ENTIRE_numeric_source_rows_class_stability state allocation first second coordinates,
    marked_tower_allocated_actual_ENTIRE_numeric_child_edges_class_stability state allocation first second coordinates⟩

end NamedPrimitiveClassStability

section NamedNumericClassGetters
variable (state : MarkedStrongState.{u})
variable (allocation : MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks)
variable (loopless : Loopless state.relation) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)

noncomputable def markedTowerAllocatedCompleteDecorationNumericOuter
    (value : MarkedTowerAllocatedIndependentDecorationFiber state allocation) :=
  Quotient.lift (fun decoration => markedTowerAllocatedIndependentDecorationNumericOuter state allocation loopless decoration accepted)
    (fun first second coords => marked_tower_allocated_actual_ENTIRE_numeric_outer_class_stability
      state allocation loopless accepted first second coords) value

noncomputable def markedTowerAllocatedCompleteDecorationNamedKey
    (value : MarkedTowerAllocatedIndependentDecorationFiber state allocation) :=
  Quotient.lift (fun decoration => markedTowerAllocatedIndependentDecorationNamedKey state allocation loopless decoration accepted)
    (fun first second coords => marked_tower_allocated_actual_ENTIRE_FULL_named_key_class_stability
      state allocation loopless accepted first second coords) value

noncomputable def markedTowerAllocatedCompleteDecorationNumericSources
    (value : MarkedTowerAllocatedIndependentDecorationFiber state allocation) :=
  Quotient.lift (fun decoration => fun a n => markedTowerAllocatedIndependentDecorationNumericSourceRow state allocation decoration a n)
    (fun first second coords => funext (fun a => funext (fun n => propext
      (marked_tower_allocated_actual_ENTIRE_numeric_source_rows_class_stability state allocation first second coords a n)))) value


noncomputable def markedTowerAllocatedCompleteDecorationNumericChildGraphs
    (value : MarkedTowerAllocatedIndependentDecorationFiber state allocation) :=
  Quotient.lift (fun decoration => fun n a b => markedTowerAllocatedIndependentDecorationNumericChildEdges state allocation decoration n a b)
    (fun first second coords => funext (fun n => funext (fun a => funext (fun b => propext
      (marked_tower_allocated_actual_ENTIRE_numeric_child_edges_class_stability state allocation first second coords n a b))))) value


theorem marked_tower_allocated_actual_ENTIRE_numeric_projection_native_and_sources
    (value : MarkedTowerAllocatedIndependentDecorationFiber state allocation) :
    LevelCanonicalNamedChildSelection ((markedLevelVertices state).elements.length-1)
      (selectionSize (markedLevelVertices state).elements
        (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame state) state.marks))
      (selectionSize (markedLevelVertices state).elements
        (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state))) false
      (markedTowerAllocatedCompleteDecorationNamedKey state allocation loopless accepted value).1
      (markedTowerAllocatedCompleteDecorationNamedKey state allocation loopless accepted value).2.val
      (markedTowerAllocatedCompleteDecorationNumericOuter state allocation loopless accepted value) ∧
    (∀ n m,(markedTowerAllocatedCompleteDecorationNumericOuter state allocation loopless accepted value).val n m ↔
      ∃ a,((markedTowerAllocatedCompleteDecorationNumericOwnerLabels state allocation loopless accepted).forward value).val a=n ∧
        markedTowerAllocatedCompleteDecorationNumericSources state allocation value a m) := by
  refine Quotient.inductionOn value (fun decoration => ?_)
  exact ⟨marked_tower_allocated_actual_ENTIRE_numeric_FULL_named_selection state allocation loopless decoration accepted,
    marked_tower_allocated_actual_ENTIRE_numeric_outer_source_coverage state allocation loopless decoration accepted⟩

end NamedNumericClassGetters

end ReducibleFlow.Formal


/-! Actual returned-node naming, native getters and physical fresh-source recovery. -/
namespace ReducibleFlow.Formal
open Classical
universe u v

noncomputable def markedTowerRelabeledActualLevelGraphIso
    (state : MarkedStrongState.{u}) {C : Type v} (labels : LabelIso state.carrier C) :
    GraphIso (markedLevelRelation state)
      (markedLevelRelation (selfcoreOrderedMarkedStateRelabel state labels)) where
  forward := (selfcoreOrderedMarkedLevelLabels state labels).forward
  backward := (selfcoreOrderedMarkedLevelLabels state labels).backward
  left_inverse := (selfcoreOrderedMarkedLevelLabels state labels).left_inverse
  right_inverse := (selfcoreOrderedMarkedLevelLabels state labels).right_inverse
  edge_iff := by
    intro q r
    let level := selfcoreOrderedMarkedLevelLabels state labels
    let target := selfcoreOrderedMarkedStateRelabel state labels
    constructor
    · rintro ⟨different,a,b,ha,hb,edge⟩
      refine ⟨fun same => different (label_iso_injective level same),labels.forward a,labels.forward b,
        (selfcore_ordered_marked_level_ALL_physical_label_coordinates state labels a).symm.trans (congrArg level.forward ha),
        (selfcore_ordered_marked_level_ALL_physical_label_coordinates state labels b).symm.trans (congrArg level.forward hb),
        (selfcoreOrderedMarkedStateGraphIso state labels).edge_iff a b |>.mp edge⟩
    · rintro ⟨different,a,b,ha,hb,edge⟩
      have owner : ∀ x,markedLevelLabel state (labels.backward x)=level.backward (markedLevelLabel target x) := by
        intro x
        have coord := selfcore_ordered_marked_level_ALL_physical_label_coordinates state labels (labels.backward x)
        change level.forward (markedLevelLabel state (labels.backward x))=markedLevelLabel target (labels.forward (labels.backward x)) at coord
        exact (level.left_inverse _).symm.trans ((congrArg level.backward coord).trans
          (congrArg (fun z => level.backward (markedLevelLabel target z)) (labels.right_inverse x)))
      refine ⟨fun same => different (congrArg level.forward same),labels.backward a,labels.backward b,
        (owner a).trans ((congrArg level.backward ha).trans (level.left_inverse q)),
        (owner b).trans ((congrArg level.backward hb).trans (level.left_inverse r)),?_⟩
      exact (selfcoreOrderedMarkedStateGraphIso state labels).symm.edge_iff a b |>.mp edge

theorem marked_tower_relabeled_ENTIRE_actual_level_marks
    (state : MarkedStrongState.{u}) {C : Type v} (labels : LabelIso state.carrier C) (q : MarkedLevelVertex state) :
    MarkedLevelRoots (selfcoreOrderedMarkedStateRelabel state labels)
      ((selfcoreOrderedMarkedLevelLabels state labels).forward q) ↔ MarkedLevelRoots state q := by
  let level := selfcoreOrderedMarkedLevelLabels state labels
  let target := selfcoreOrderedMarkedStateRelabel state labels
  constructor
  · rintro ⟨a,marked,owner⟩
    refine ⟨labels.backward a,marked,?_⟩
    apply label_iso_injective level
    exact (selfcore_ordered_marked_level_ALL_physical_label_coordinates state labels (labels.backward a)).trans
      ((congrArg (markedLevelLabel target) (labels.right_inverse a)).trans owner)
  · rintro ⟨a,marked,owner⟩
    refine ⟨labels.forward a,?_,?_⟩
    · change state.marks (labels.backward (labels.forward a))
      rw [labels.left_inverse]
      exact marked
    · exact (selfcore_ordered_marked_level_ALL_physical_label_coordinates state labels a).symm.trans
        (congrArg level.forward owner)

noncomputable def markedTowerRelabeledActualReturnSurvivorIso
    (state : MarkedStrongState.{u}) {C : Type v} (labels : LabelIso state.carrier C)
    (r : MarkedLevelVertex state) :
    GraphIso (inducedRelation (markedLevelRelation state) (fun q => q≠r))
      (inducedRelation (markedLevelRelation (selfcoreOrderedMarkedStateRelabel state labels))
        (fun q => q≠(selfcoreOrderedMarkedLevelLabels state labels).forward r)) where
  forward q := ⟨(selfcoreOrderedMarkedLevelLabels state labels).forward q.val,
    fun same => q.property (label_iso_injective (selfcoreOrderedMarkedLevelLabels state labels) same)⟩
  backward q := ⟨(selfcoreOrderedMarkedLevelLabels state labels).backward q.val,
    fun same => q.property (((selfcoreOrderedMarkedLevelLabels state labels).right_inverse q.val).symm.trans
      (congrArg (selfcoreOrderedMarkedLevelLabels state labels).forward same))⟩
  left_inverse q := Subtype.ext ((selfcoreOrderedMarkedLevelLabels state labels).left_inverse q.val)
  right_inverse q := Subtype.ext ((selfcoreOrderedMarkedLevelLabels state labels).right_inverse q.val)
  edge_iff q r := (markedTowerRelabeledActualLevelGraphIso state labels).edge_iff q.val r.val

theorem marked_tower_relabeled_ENTIRE_actual_native_return_spec
    (state : MarkedStrongState.{u}) {C : Type v} (labels : LabelIso state.carrier C)
    (ret : Option (MarkedLevelVertex state)) (returns : MarkedLevelNativeReturnSpec state ret) :
    MarkedLevelNativeReturnSpec (selfcoreOrderedMarkedStateRelabel state labels)
      (ret.map (selfcoreOrderedMarkedLevelLabels state labels).forward) := by
  let level := selfcoreOrderedMarkedLevelLabels state labels
  let target := selfcoreOrderedMarkedStateRelabel state labels
  have root : level.forward (markedLevelLabel state state.header)=markedLevelLabel target target.header :=
    selfcore_ordered_marked_level_ALL_physical_label_coordinates state labels state.header
  constructor
  · intro r returned
    have original := (label_iso_option_some level ret r).mp returned
    have proper := returns.proper (level.backward r) original
    refine ⟨?_,?_⟩
    · intro same
      apply proper.1
      exact (congrArg level.backward (same.trans root.symm)).trans (level.left_inverse _)
    · intro marked
      have old := (marked_tower_relabeled_ENTIRE_actual_level_marks state labels (level.backward r)).mp
      rw [level.right_inverse] at old
      exact proper.2 (old marked)
  · intro r returned
    have original := (label_iso_option_some level ret r).mp returned
    have physical := returns.physical (level.backward r) original
    have survivors := graph_iso_strong (markedTowerRelabeledActualReturnSurvivorIso state labels (level.backward r)) physical.1
    change Strong (inducedRelation (markedLevelRelation target) (fun q => q≠level.forward (level.backward r))) at survivors
    rw [level.right_inverse] at survivors
    refine ⟨survivors,?_⟩
    intro q
    have edge := (markedTowerRelabeledActualLevelGraphIso state labels).edge_iff (level.backward r) (level.backward q)
    change _ ↔ markedLevelRelation target (level.forward (level.backward r)) (level.forward (level.backward q)) at edge
    rw [level.right_inverse,level.right_inverse] at edge
    exact edge.symm.trans ((physical.2 (level.backward q)).trans ⟨
      fun same => (level.right_inverse q).symm.trans ((congrArg level.forward same).trans root),
      fun same => (congrArg level.backward (same.trans root.symm)).trans (level.left_inverse _)⟩)


noncomputable def markedTowerOriginalNodeIdentityGraft
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (loopless : Loopless (node.returnState state).relation) : MarkedTowerPhysicalGraftChoices state node loopless := by
  refine ⟨markedTowerLevelGraph (node.returnState state) loopless,?_⟩
  intro a r returned
  have same := Option.some.inj returned
  subst r
  exact and_comm

theorem marked_tower_original_node_ENTIRE_identity_graft_graph
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (loopless : Loopless (node.returnState state).relation) :
    markedTowerPhysicalGraftRelation state node loopless (markedTowerOriginalNodeIdentityGraft state node loopless)=state.relation := by
  funext a b
  unfold markedTowerPhysicalGraftRelation
  split
  · split <;> rfl
  · rfl

theorem marked_tower_original_node_ENTIRE_derived_return_core
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (loopless : Loopless (node.returnState state).relation) (core : CoreSelfcoreShape state) :
    CoreSelfcoreShape (node.returnState state) := by
  let graph := markedTowerOriginalNodeIdentityGraft state node loopless
  have same := marked_tower_original_node_ENTIRE_identity_graft_graph state node loopless
  have descent : HierarchyDescent (markedTowerPhysicalGraftRelation state node loopless graph)
      (fun _ => True) state.header node.region node.entry.val := by
    rw [same]
    exact node.descent
  have whole : CoreSelfcoreShape (markedTowerPhysicalGraftState state node loopless graph) := by
    change ∀ T b,HierarchyDescent (markedTowerPhysicalGraftRelation state node loopless graph)
      (fun _ => True) state.header T b → ¬T state.header → (∀ q,T q → ¬state.marks q) → ∃ q,T=fun r => r=q
    rw [same]
    exact core
  exact marked_tower_graft_ENTIRE_whole_core_derives_return_core state node loopless graph descent whole

theorem marked_tower_original_node_ENTIRE_actual_native_return_spec
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state) :
    MarkedLevelNativeReturnSpec (node.returnState state) (some (markedLevelLabel (node.returnState state) none)) := by
  constructor
  · intro r returned
    have same := Option.some.inj returned
    subst r
    refine ⟨Ne.symm (selfcore_original_node_physical_return_header_different state node),?_⟩
    rintro ⟨a,marked,owner⟩
    have fresh := (original_tower_return_fresh_fiber state node a).mp owner
    rw [fresh] at marked
    exact marked
  · intro r returned
    have same := Option.some.inj returned
    subst r
    exact ⟨selfcore_original_node_physical_return_survivors_strong state node,
      selfcore_original_node_physical_return_sole_exit state node⟩

section ActualReturnedNaming
variable (state : MarkedStrongState.{u})
variable (allocation : MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks)
variable (fresh : state.carrier)
variable (singleton : ∀ a,markedLevelLabel state a=markedLevelLabel state fresh ↔ a=fresh)
variable (returns : MarkedLevelNativeReturnSpec state (some (markedLevelLabel state fresh)))

noncomputable def markedTowerAllocatedActualFresh :=
  (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val.forward fresh

include singleton in
theorem marked_tower_allocated_actual_ENTIRE_fresh_entry :
    markedTowerAllocatedActualFresh state allocation fresh=allocation.entry (markedLevelLabel state fresh) := by
  have entry : markedLevelEntry state (markedLevelLabel state fresh)=fresh :=
    (singleton _).mp (marked_level_entry_spec state _).1
  exact (congrArg (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val.forward entry).symm.trans
    (marked_tower_physical_ENTIRE_allocation_global_entry state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation _)

include singleton in
theorem marked_tower_allocated_actual_ENTIRE_fresh_fixed
    (pin : allocation.entry (markedLevelLabel state fresh)=fresh) :
    markedTowerAllocatedActualFresh state allocation fresh=fresh :=
  (marked_tower_allocated_actual_ENTIRE_fresh_entry state allocation fresh singleton).trans pin

include singleton in
theorem marked_tower_original_ENTIRE_fresh_is_own_slot :
    ¬markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) (markedLevelLabel state fresh) := by
  rintro ⟨_,a,b,ha,hb,ne⟩
  exact ne (((singleton a).mp ha).trans ((singleton b).mp hb).symm)

include returns in
theorem marked_tower_allocated_actual_ENTIRE_fresh_return_spec :
    MarkedLevelNativeReturnSpec (markedTowerCanonicalAllocatedState state allocation)
      (some (markedLevelLabel (markedTowerCanonicalAllocatedState state allocation)
        (markedTowerAllocatedActualFresh state allocation fresh))) :=
  marked_tower_relabeled_ENTIRE_actual_native_return_spec state
    (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
    (some (markedLevelLabel state fresh)) returns

include singleton returns in
theorem marked_tower_original_ENTIRE_actual_fresh_slot_colors :
    LevelSlotColorSpec (markedLevelLabel state state.header)
      (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame state) state.marks)
      (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state))
      (some (markedLevelLabel state fresh)) := by
  refine ⟨fun _ member => member.1,fun _ member => member.1,
    fun _ single child => single.2.2 child.2,?_⟩
  intro r returned
  have same := Option.some.inj returned
  subst r
  have proper := returns.proper (markedLevelLabel state fresh) rfl
  exact ⟨proper.1,fun single => proper.2 single.2.1,
    marked_tower_original_ENTIRE_fresh_is_own_slot state fresh singleton⟩

variable (loopless : Loopless state.relation)
variable (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
variable (decoration : MarkedTowerAllocatedIndependentTreeDecoration state allocation)

include singleton in
theorem marked_tower_allocated_actual_ENTIRE_decoration_fresh_name :
    decoration.names.forward (decoration.frame.owner (markedTowerAllocatedActualFresh state allocation fresh))=
      markedLevelLabel state fresh := by
  have entry := marked_tower_allocated_actual_ENTIRE_fresh_entry state allocation fresh singleton
  exact (congrArg (fun a => decoration.names.forward (decoration.frame.owner a)) entry).trans
    (decoration.ownLevel (markedLevelLabel state fresh)
      (marked_tower_original_ENTIRE_fresh_is_own_slot state fresh singleton))

include returns accepted in
theorem marked_tower_allocated_actual_ENTIRE_decoration_fresh_native_levels :
    MarkedTowerPhysicalTreeNativeLevels (markedTowerAllocatedIndependentDecorationCode state allocation decoration)
      (markedTowerCanonicalAllocatedState state allocation).marks (some (markedTowerAllocatedActualFresh state allocation fresh)) := by
  let target := markedTowerCanonicalAllocatedState state allocation
  have joint : TowerPhysicalJointCore (markedTowerPhysicalTreeRelation (markedTowerAllocatedIndependentDecorationCode state allocation decoration)) target.header target.marks := by
    change TowerPhysicalJointCore (markedTowerPhysicalTreeRelation (.node decoration.frame decoration.sources decoration.children)) target.header target.marks
    rw [decoration.graph]
    exact ⟨(marked_tower_canonical_allocation_ENTIRE_joint_core_header_marks state allocation accepted).1,
      (marked_tower_canonical_allocation_ENTIRE_joint_core_header_marks state allocation accepted).2.1⟩
  have conditions := (marked_tower_physical_ENTIRE_joint_core_iff_local_conditions target.vertices
    (markedTowerAllocatedIndependentDecorationCode state allocation decoration) target.header target.marks
    decoration.body decoration.faithful decoration.pins).mp joint
  exact marked_tower_physical_ENTIRE_actual_native_return_levels target.vertices target.relation target.header target.marks
    target.strong target.headerValid (markedTowerAllocatedIndependentDecorationCode state allocation decoration)
    decoration.body decoration.faithful decoration.pins decoration.graph
    (marked_tower_canonical_allocation_ENTIRE_joint_core_header_marks state allocation accepted).1 conditions.2
    (some (markedTowerAllocatedActualFresh state allocation fresh))
    (marked_tower_allocated_actual_ENTIRE_fresh_return_spec state allocation fresh returns)


abbrev MarkedTowerOriginalReturnedNumericName (state : MarkedStrongState.{u}) :=
  LevelNumericInputVertex ((markedLevelVertices state).elements.length-1)
    (selectionSize (markedLevelVertices state).elements (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame state) state.marks))
    (selectionSize (markedLevelVertices state).elements (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state))) true

noncomputable def markedTowerOriginalReturnedNumericNameLabels :=
  markedTowerPhysicalNativeNumericSlots (markedTowerOriginalPhysicalLevelFrame state) state.marks
    (some (markedLevelLabel state fresh))
    (marked_tower_original_ENTIRE_actual_fresh_slot_colors state fresh singleton returns)
    (markedTowerPhysicalActualNativeChildIndexing _)

def MarkedTowerAllocatedActualReturnedNumericOwnerFiber :=
  {owner : state.carrier → MarkedTowerOriginalReturnedNumericName state //
    owner (markedTowerCanonicalAllocatedState state allocation).header=
      (markedTowerOriginalReturnedNumericNameLabels state fresh singleton returns).forward (markedLevelLabel state state.header) ∧
    (∀ a b,owner a=owner b ↔ markedLevelLabel (markedTowerCanonicalAllocatedState state allocation) a=
      markedLevelLabel (markedTowerCanonicalAllocatedState state allocation) b) ∧
    (∀ n,∃ a,owner a=n) ∧
    ∀ q,¬ markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) q →
      owner (allocation.entry q)=(markedTowerOriginalReturnedNumericNameLabels state fresh singleton returns).forward q}

noncomputable def markedTowerAllocatedActualReturnedNumericOwnerFiberLabels :
    LabelIso (MarkedTowerAllocatedActualChildNameFiber state allocation)
      (MarkedTowerAllocatedActualReturnedNumericOwnerFiber state allocation fresh singleton returns) where
  forward naming := ⟨fun a => (markedTowerOriginalReturnedNumericNameLabels state fresh singleton returns).forward (naming.val a),by
    refine ⟨congrArg _ naming.property.1,?_,?_,?_⟩
    · intro a b
      exact (⟨label_iso_injective (markedTowerOriginalReturnedNumericNameLabels state fresh singleton returns),congrArg _⟩ :
        _ ↔ naming.val a=naming.val b).trans (naming.property.2.1 a b)
    · intro n
      obtain ⟨a,ha⟩ := naming.property.2.2.1 ((markedTowerOriginalReturnedNumericNameLabels state fresh singleton returns).backward n)
      exact ⟨a,(congrArg _ ha).trans ((markedTowerOriginalReturnedNumericNameLabels state fresh singleton returns).right_inverse n)⟩
    · intro q own
      exact congrArg _ (naming.property.2.2.2 q own)⟩
  backward naming := ⟨fun a => (markedTowerOriginalReturnedNumericNameLabels state fresh singleton returns).backward (naming.val a),by
    refine ⟨(congrArg _ naming.property.1).trans ((markedTowerOriginalReturnedNumericNameLabels state fresh singleton returns).left_inverse _),?_,?_,?_⟩
    · intro a b
      exact (⟨label_iso_injective (markedTowerOriginalReturnedNumericNameLabels state fresh singleton returns).symm,congrArg _⟩ :
        _ ↔ naming.val a=naming.val b).trans (naming.property.2.1 a b)
    · intro q
      obtain ⟨a,ha⟩ := naming.property.2.2.1 ((markedTowerOriginalReturnedNumericNameLabels state fresh singleton returns).forward q)
      exact ⟨a,(congrArg _ ha).trans ((markedTowerOriginalReturnedNumericNameLabels state fresh singleton returns).left_inverse q)⟩
    · intro q own
      exact (congrArg _ (naming.property.2.2.2 q own)).trans
        ((markedTowerOriginalReturnedNumericNameLabels state fresh singleton returns).left_inverse q)⟩
  left_inverse naming := Subtype.ext (funext (fun a => (markedTowerOriginalReturnedNumericNameLabels state fresh singleton returns).left_inverse (naming.val a)))
  right_inverse naming := Subtype.ext (funext (fun a => (markedTowerOriginalReturnedNumericNameLabels state fresh singleton returns).right_inverse (naming.val a)))

noncomputable def markedTowerAllocatedActualReturnedNumericOwnerFiberListing :
    FiniteListing (MarkedTowerAllocatedActualReturnedNumericOwnerFiber state allocation fresh singleton returns) :=
  selfcoreOrderedListingRelabel (markedTowerAllocatedActualChildNameFiberListing state allocation)
    (markedTowerAllocatedActualReturnedNumericOwnerFiberLabels state allocation fresh singleton returns)

theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_owner_fiber_J_factorial :
    finiteCardinality ⟨markedTowerAllocatedActualReturnedNumericOwnerFiberListing state allocation fresh singleton returns⟩=
      Factorial (selectionSize (markedLevelVertices state).elements
        (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state))) := by
  let labels := markedTowerAllocatedActualReturnedNumericOwnerFiberLabels state allocation fresh singleton returns
  exact (cardinality_bijection ⟨markedTowerAllocatedActualReturnedNumericOwnerFiberListing state allocation fresh singleton returns⟩
    ⟨markedTowerAllocatedActualChildNameFiberListing state allocation⟩ labels.backward labels.forward
    labels.right_inverse labels.left_inverse).trans
    (marked_tower_allocated_actual_ENTIRE_child_name_fiber_J_factorial state allocation)

noncomputable def markedTowerAllocatedCompleteDecorationReturnedNumericOwnerLabels
    (loopless : Loopless state.relation) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    LabelIso (MarkedTowerAllocatedIndependentDecorationFiber state allocation)
      (MarkedTowerAllocatedActualReturnedNumericOwnerFiber state allocation fresh singleton returns) :=
  (markedTowerAllocatedIndependentDecorationFiberLabels state allocation loopless accepted).trans
    (markedTowerAllocatedActualReturnedNumericOwnerFiberLabels state allocation fresh singleton returns)


noncomputable def markedTowerAllocatedIndependentDecorationReturnedNamedOuterLabels :
    LabelIso (MarkedTowerPhysicalNativeOuter decoration.frame
      (markedTowerCanonicalAllocatedState state allocation).marks
      (some (decoration.frame.owner (markedTowerAllocatedActualFresh state allocation fresh))))
      (MarkedTowerPhysicalNativeOuter (markedTowerOriginalPhysicalLevelFrame state) state.marks
        (some (markedLevelLabel state fresh))) :=
  levelMarkedFlatGraphRelabelLabels decoration.frame.vertices (markedLevelVertices state) decoration.names
    decoration.frame.root (markedLevelLabel state state.header)
    (fun q => markedTowerPhysicalSingletonSlots decoration.frame (markedTowerCanonicalAllocatedState state allocation).marks q ∨
      markedTowerPhysicalChildSlots decoration.frame q)
    (fun q => markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame state) state.marks q ∨
      markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state) q)
    (some (decoration.frame.owner (markedTowerAllocatedActualFresh state allocation fresh)))
    (some (markedLevelLabel state fresh)) decoration.root
    (fun q => or_congr
      (marked_tower_allocated_actual_ENTIRE_decoration_named_singleton_slots state allocation loopless decoration accepted q)
      (marked_tower_allocated_actual_ENTIRE_decoration_named_child_slots state allocation loopless decoration q))
    (congrArg some (marked_tower_allocated_actual_ENTIRE_decoration_fresh_name state allocation fresh singleton decoration))

noncomputable def markedTowerAllocatedIndependentDecorationReturnedNamedOuter :=
  (markedTowerAllocatedIndependentDecorationReturnedNamedOuterLabels state allocation fresh singleton loopless accepted decoration).forward
    (markedTowerPhysicalActualNativeOuter decoration.frame (markedTowerCanonicalAllocatedState state allocation).marks
      (some (markedTowerAllocatedActualFresh state allocation fresh)) decoration.sources decoration.children
      (marked_tower_allocated_actual_ENTIRE_decoration_fresh_native_levels state allocation fresh returns accepted decoration))

noncomputable def markedTowerAllocatedIndependentDecorationReturnedNamedKey :=
  levelActualNamedChildInputKey (markedLevelVertices state)
    (markedTowerPhysicalActualNativeChildIndexing (markedTowerOriginalPhysicalLevelFrame state))
    (markedTowerAllocatedIndependentDecorationReturnedNamedOuter state allocation fresh singleton returns loopless accepted decoration)

noncomputable def markedTowerAllocatedIndependentDecorationReturnedNumericOuterLabels :=
  (markedTowerAllocatedIndependentDecorationReturnedNamedOuterLabels state allocation fresh singleton loopless accepted decoration).trans
    (markedTowerPhysicalNativeNumericOuterLabels (markedTowerOriginalPhysicalLevelFrame state) state.marks
      (some (markedLevelLabel state fresh))
      (marked_tower_original_ENTIRE_actual_fresh_slot_colors state fresh singleton returns)
      (markedTowerPhysicalActualNativeChildIndexing _))

noncomputable def markedTowerAllocatedIndependentDecorationReturnedNumericOuter :=
  (markedTowerPhysicalNativeNumericOuterLabels (markedTowerOriginalPhysicalLevelFrame state) state.marks
    (some (markedLevelLabel state fresh))
    (marked_tower_original_ENTIRE_actual_fresh_slot_colors state fresh singleton returns)
    (markedTowerPhysicalActualNativeChildIndexing _)).forward
    (markedTowerAllocatedIndependentDecorationReturnedNamedOuter state allocation fresh singleton returns loopless accepted decoration)

noncomputable def markedTowerAllocatedIndependentDecorationReturnedNumericSlots :=
  decoration.names.trans (markedTowerOriginalReturnedNumericNameLabels state fresh singleton returns)

theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_fresh_pin :
    some ((markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns decoration).forward
      (decoration.frame.owner (markedTowerAllocatedActualFresh state allocation fresh)))=
        levelNumericInputReturn ((markedLevelVertices state).elements.length-1)
          (selectionSize (markedLevelVertices state).elements (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame state) state.marks))
          (selectionSize (markedLevelVertices state).elements (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state))) true := by
  have coordinate := marked_tower_allocated_actual_ENTIRE_decoration_fresh_name state allocation fresh singleton decoration
  have numeric := level_named_canonical_input_return (markedLevelVertices state)
    (marked_tower_original_ENTIRE_actual_fresh_slot_colors state fresh singleton returns)
    (markedTowerPhysicalActualNativeChildIndexing (markedTowerOriginalPhysicalLevelFrame state))
  exact (congrArg (fun q => some ((markedTowerOriginalReturnedNumericNameLabels state fresh singleton returns).forward q)) coordinate).trans numeric

noncomputable def markedTowerAllocatedIndependentDecorationReturnedNumericSourceRow
    (a : state.carrier) (n : MarkedTowerOriginalReturnedNumericName state) : Prop :=
  (markedTowerPhysicalTreeLevelData (.node decoration.frame decoration.sources decoration.children)).shots a
    (decoration.frame.entry ((markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns decoration).backward n))

theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_outer_physical_arcs
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) (q r : decoration.frame.quotient) :
    (markedTowerAllocatedIndependentDecorationReturnedNumericOuter state allocation fresh singleton returns loopless accepted decoration).val
      ((markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns decoration).forward q)
      ((markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns decoration).forward r) ↔
        decoration.frame.outer.val q r := by
  exact (transportedRelationIso (markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns decoration)
    decoration.frame.outer.val).edge_iff q r |>.symm

theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_outer_source_coverage
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) (n m : MarkedTowerOriginalReturnedNumericName state) :
    (markedTowerAllocatedIndependentDecorationReturnedNumericOuter state allocation fresh singleton returns loopless accepted decoration).val n m ↔
      ∃ a,(markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns decoration).forward
        (decoration.frame.owner a)=n ∧
          markedTowerAllocatedIndependentDecorationReturnedNumericSourceRow state allocation fresh singleton returns decoration a m := by
  let labels := markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns decoration
  have edge := marked_tower_allocated_actual_ENTIRE_returned_numeric_outer_physical_arcs state allocation fresh singleton returns loopless decoration accepted
    (labels.backward n) (labels.backward m)
  have forward : labels.forward (labels.backward n)=n := labels.right_inverse n
  have target : labels.forward (labels.backward m)=m := labels.right_inverse m
  rw [forward,target] at edge
  exact edge.trans ((marked_tower_physical_level_ALL_outer_source_columns decoration.frame decoration.sources
    decoration.children (labels.backward n) (labels.backward m)).trans (by
      constructor
      · rintro ⟨a,owner,shot⟩
        exact ⟨a,(congrArg labels.forward owner).trans (labels.right_inverse n),shot⟩
      · rintro ⟨a,owner,shot⟩
        exact ⟨a,(congrArg labels.backward owner).symm.trans (labels.left_inverse _)|>.symm,shot⟩))

theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_FULL_named_selection
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    LevelCanonicalNamedChildSelection ((markedLevelVertices state).elements.length-1)
      (selectionSize (markedLevelVertices state).elements
        (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame state) state.marks))
      (selectionSize (markedLevelVertices state).elements
        (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state))) true
      (markedTowerAllocatedIndependentDecorationReturnedNamedKey state allocation fresh singleton returns loopless accepted decoration).1
      (markedTowerAllocatedIndependentDecorationReturnedNamedKey state allocation fresh singleton returns loopless accepted decoration).2.val
      (markedTowerAllocatedIndependentDecorationReturnedNumericOuter state allocation fresh singleton returns loopless accepted decoration) :=
  (level_named_canonical_graph_selection (markedLevelVertices state)
    (marked_tower_original_ENTIRE_actual_fresh_slot_colors state fresh singleton returns)
    (markedTowerPhysicalActualNativeChildIndexing (markedTowerOriginalPhysicalLevelFrame state))
    (markedTowerAllocatedIndependentDecorationReturnedNamedKey state allocation fresh singleton returns loopless accepted decoration).1
    (markedTowerAllocatedIndependentDecorationReturnedNamedKey state allocation fresh singleton returns loopless accepted decoration).2.val
    (markedTowerAllocatedIndependentDecorationReturnedNamedOuter state allocation fresh singleton returns loopless accepted decoration)).mpr
    ((level_actual_named_child_input_key_selection _ _ _ _).mp rfl)


noncomputable def markedTowerAllocatedIndependentDecorationReturnedNumericChildEdges
    (n : MarkedTowerOriginalReturnedNumericName state) (a b : Option state.carrier) : Prop :=
  let q := (markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns decoration).backward n
  ∃ fat : MarkedTowerPhysicalCellFat decoration.frame q,
  ∃ x y : Option (SelfcoreTowerCell decoration.frame.owner q),
    x.map Subtype.val=a ∧ y.map Subtype.val=b ∧
      markedTowerPhysicalTreeRelation (decoration.children q fat) x y


theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_child_graphs_are_actual_returns
    (n : MarkedTowerOriginalReturnedNumericName state) (a b : Option state.carrier) :
    markedTowerAllocatedIndependentDecorationReturnedNumericChildEdges state allocation fresh singleton returns decoration n a b ↔
      let q := (markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns decoration).backward n
      ∃ _fat : MarkedTowerPhysicalCellFat decoration.frame q,
      ∃ x y : Option (SelfcoreTowerCell decoration.frame.owner q),
        x.map Subtype.val=a ∧ y.map Subtype.val=b ∧
          returnRelation (markedTowerCanonicalAllocatedState state allocation).relation
            (fun v => decoration.frame.owner v=q) ⟨decoration.frame.entry q,decoration.frame.entryIn q⟩ x y := by
  let q := (markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns decoration).backward n
  change (∃ fat : MarkedTowerPhysicalCellFat decoration.frame q,
    ∃ x y : Option (SelfcoreTowerCell decoration.frame.owner q),
      x.map Subtype.val=a ∧ y.map Subtype.val=b ∧ markedTowerPhysicalTreeRelation (decoration.children q fat) x y) ↔ _
  have actual : ∀ fat : MarkedTowerPhysicalCellFat decoration.frame q,
      markedTowerPhysicalTreeRelation (decoration.children q fat)=
        returnRelation (markedTowerCanonicalAllocatedState state allocation).relation
          (fun v => decoration.frame.owner v=q) ⟨decoration.frame.entry q,decoration.frame.entryIn q⟩ := by
    intro fat
    rw [(decoration.faithful q fat).1,decoration.graph]
    rfl
  constructor
  · rintro ⟨fat,x,y,hx,hy,edge⟩
    exact ⟨fat,x,y,hx,hy,Eq.mp (congrFun (congrFun (actual fat) x) y) edge⟩
  · rintro ⟨fat,x,y,hx,hy,edge⟩
    exact ⟨fat,x,y,hx,hy,Eq.mpr (congrFun (congrFun (actual fat) x) y) edge⟩



include singleton loopless in
theorem marked_tower_allocated_actual_ENTIRE_decoration_fresh_physical_entry :
    decoration.frame.entry (decoration.frame.owner (markedTowerAllocatedActualFresh state allocation fresh))=
      markedTowerAllocatedActualFresh state allocation fresh := by
  let labels := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
  let coords := markedTowerAllocatedIndependentDecorationAllocatedCoordinates state allocation loopless decoration
  have color := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).property fresh
  have quotient : coords.quotient.forward (decoration.frame.owner (markedTowerAllocatedActualFresh state allocation fresh))=
      markedLevelLabel state fresh := (coords.owner _).trans color
  exact (coords.entry _).symm.trans ((congrArg allocation.entry quotient).trans
    (marked_tower_allocated_actual_ENTIRE_fresh_entry state allocation fresh singleton).symm)

include loopless in
theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_fresh_source_column
    (a : state.carrier) (n : MarkedTowerOriginalReturnedNumericName state)
    (returned : some n=levelNumericInputReturn ((markedLevelVertices state).elements.length-1)
      (selectionSize (markedLevelVertices state).elements (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame state) state.marks))
      (selectionSize (markedLevelVertices state).elements (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state))) true) :
    markedTowerAllocatedIndependentDecorationReturnedNumericSourceRow state allocation fresh singleton returns decoration a n ↔
      (markedTowerPhysicalTreeLevelData (.node decoration.frame decoration.sources decoration.children)).shots a
        (markedTowerAllocatedActualFresh state allocation fresh) := by
  let labels := markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns decoration
  have pin := marked_tower_allocated_actual_ENTIRE_returned_numeric_fresh_pin state allocation fresh singleton returns decoration
  have forward := Option.some.inj (pin.trans returned.symm)
  have backward : labels.backward n=decoration.frame.owner (markedTowerAllocatedActualFresh state allocation fresh) :=
    (congrArg labels.backward forward).symm.trans (labels.left_inverse _)
  change (markedTowerPhysicalTreeLevelData (.node decoration.frame decoration.sources decoration.children)).shots a (decoration.frame.entry (labels.backward n)) ↔ _
  exact Iff.of_eq (congrArg (fun b => (markedTowerPhysicalTreeLevelData (.node decoration.frame decoration.sources decoration.children)).shots a b)
    ((congrArg decoration.frame.entry backward).trans
      (marked_tower_allocated_actual_ENTIRE_decoration_fresh_physical_entry state allocation fresh singleton loopless decoration)))

include singleton loopless in
theorem marked_tower_allocated_actual_ENTIRE_decoration_fresh_fiber
    (a : state.carrier)
    (same : decoration.frame.owner a=
      decoration.frame.owner (markedTowerAllocatedActualFresh state allocation fresh)) :
    a=markedTowerAllocatedActualFresh state allocation fresh := by
  let global := markedTowerPhysicalAllocationGlobalLabels state.vertices
    (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation
  let coords := markedTowerAllocatedIndependentDecorationAllocatedCoordinates state allocation loopless decoration
  have owners : allocation.owner a=allocation.owner (global.val.forward fresh) :=
    (coords.owner a).symm.trans ((congrArg coords.quotient.forward same).trans (coords.owner _))
  have old : markedLevelLabel state (global.val.backward a)=markedLevelLabel state fresh :=
    (global.property (global.val.backward a)).symm.trans
      ((congrArg allocation.owner (global.val.right_inverse a)).trans (owners.trans (global.property fresh)))
  exact (global.val.right_inverse a).symm.trans
    (congrArg global.val.forward ((singleton _).mp old))

include singleton loopless in
theorem marked_tower_allocated_actual_ENTIRE_fresh_shots_are_original_arcs
    (a : state.carrier) :
    (markedTowerPhysicalTreeLevelData (.node decoration.frame decoration.sources decoration.children)).shots a
      (markedTowerAllocatedActualFresh state allocation fresh) ↔
        (markedTowerCanonicalAllocatedState state allocation).relation a
          (markedTowerAllocatedActualFresh state allocation fresh) := by
  let target := markedTowerCanonicalAllocatedState state allocation
  let data := markedTowerPhysicalTreeInflationData target.vertices decoration.frame decoration.sources
    decoration.children decoration.body
  have level := marked_tower_physical_tree_level_data_independent target.vertices decoration.frame
    decoration.sources decoration.children decoration.body
  change markedTowerPhysicalTreeLevelData (.node decoration.frame decoration.sources decoration.children)=
    towerIndependentPhysicalLevelData decoration.frame.root data at level
  have graph : singleEntryInflationRelation data=target.relation :=
    (marked_tower_physical_tree_ENTIRE_independent_inflation target.vertices decoration.frame
      decoration.sources decoration.children decoration.body).trans decoration.graph
  have shots := tower_independent_physical_ALL_source_shots_exact decoration.frame.entryIn
    decoration.frame.root decoration.frame.outer.property.2.1 data a
      (markedTowerAllocatedActualFresh state allocation fresh)
  have shotEq := congrArg (fun d : TowerPhysicalLevelData state.carrier =>
    d.shots a (markedTowerAllocatedActualFresh state allocation fresh)) level
  have edgeEq := congrFun (congrFun graph a) (markedTowerAllocatedActualFresh state allocation fresh)
  have exactShots := (Iff.of_eq shotEq).trans
    (shots.trans (and_congr (Iff.of_eq edgeEq) Iff.rfl))
  refine exactShots.trans ⟨fun h => h.1,fun edge => ⟨edge,?_,?_⟩⟩
  · exact marked_tower_allocated_actual_ENTIRE_decoration_fresh_physical_entry
      state allocation fresh singleton loopless decoration
  · intro same
    have owner : decoration.frame.owner a=
        decoration.frame.owner (markedTowerAllocatedActualFresh state allocation fresh) :=
      (decoration.frame.entryIn _).symm.trans
        ((congrArg decoration.frame.owner same).trans (decoration.frame.entryIn _))
    have equal := marked_tower_allocated_actual_ENTIRE_decoration_fresh_fiber
      state allocation fresh singleton loopless decoration a owner
    exact markedTowerCanonicalAllocatedLoopless state allocation loopless _ (equal ▸ edge)

end ActualReturnedNaming

section NamedPrimitiveClassStability
variable (state : MarkedStrongState.{u})
variable (allocation : MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks)
variable (fresh : state.carrier)
variable (singleton : ∀ a,markedLevelLabel state a=markedLevelLabel state fresh ↔ a=fresh)
variable (returns : MarkedLevelNativeReturnSpec state (some (markedLevelLabel state fresh)))
variable (loopless : Loopless state.relation) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
variable (first second : MarkedTowerAllocatedIndependentTreeDecoration state allocation)
variable (coordinates : MarkedTowerAllocatedIndependentDecorationCoordinates state allocation first second)

include coordinates in
theorem marked_tower_allocated_actual_ENTIRE_returned_named_outer_class_stability :
    markedTowerAllocatedIndependentDecorationReturnedNamedOuter state allocation fresh singleton returns loopless accepted first=
      markedTowerAllocatedIndependentDecorationReturnedNamedOuter state allocation fresh singleton returns loopless accepted second := by
  obtain ⟨coords,shots,names,outer,_,_⟩ :=
    marked_tower_allocated_actual_ENTIRE_named_recursive_recovery state allocation first second coordinates
  apply Subtype.ext
  funext q r
  apply propext
  change first.frame.outer.val (first.names.backward q) (first.names.backward r) ↔
    second.frame.outer.val (second.names.backward q) (second.names.backward r)
  have align : ∀ q,coords.quotient.forward (first.names.backward q)=second.names.backward q := by
    intro q
    apply label_iso_injective second.names
    exact (names _).trans ((first.names.right_inverse q).trans (second.names.right_inverse q).symm)
  exact (outer _ _).trans (Iff.of_eq ((congrArg (fun t => second.frame.outer.val t (coords.quotient.forward (first.names.backward r))) (align q)).trans
    (congrArg (second.frame.outer.val (second.names.backward q)) (align r))))

include coordinates in
theorem marked_tower_allocated_actual_ENTIRE_returned_FULL_named_key_class_stability :
    markedTowerAllocatedIndependentDecorationReturnedNamedKey state allocation fresh singleton returns loopless accepted first=
      markedTowerAllocatedIndependentDecorationReturnedNamedKey state allocation fresh singleton returns loopless accepted second :=
  congrArg (levelActualNamedChildInputKey (markedLevelVertices state)
    (markedTowerPhysicalActualNativeChildIndexing (markedTowerOriginalPhysicalLevelFrame state)))
    (marked_tower_allocated_actual_ENTIRE_returned_named_outer_class_stability state allocation fresh singleton returns loopless accepted first second coordinates)


include coordinates in
theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_outer_class_stability :
    markedTowerAllocatedIndependentDecorationReturnedNumericOuter state allocation fresh singleton returns loopless accepted first=
      markedTowerAllocatedIndependentDecorationReturnedNumericOuter state allocation fresh singleton returns loopless accepted second :=
  congrArg (markedTowerPhysicalNativeNumericOuterLabels (markedTowerOriginalPhysicalLevelFrame state) state.marks (some (markedLevelLabel state fresh))
    (marked_tower_original_ENTIRE_actual_fresh_slot_colors state fresh singleton returns) (markedTowerPhysicalActualNativeChildIndexing _)).forward
    (marked_tower_allocated_actual_ENTIRE_returned_named_outer_class_stability state allocation fresh singleton returns loopless accepted first second coordinates)

include coordinates in
theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_source_rows_class_stability
    (a : state.carrier) (n : MarkedTowerOriginalReturnedNumericName state) :
    markedTowerAllocatedIndependentDecorationReturnedNumericSourceRow state allocation fresh singleton returns first a n ↔
      markedTowerAllocatedIndependentDecorationReturnedNumericSourceRow state allocation fresh singleton returns second a n := by
  obtain ⟨coords,shots,names,_,_,_⟩ :=
    marked_tower_allocated_actual_ENTIRE_named_recursive_recovery state allocation first second coordinates
  let q := (markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns first).backward n
  have align : coords.quotient.forward q=
      (markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns second).backward n := by
    apply label_iso_injective second.names
    exact (names q).trans ((first.names.right_inverse _).trans (second.names.right_inverse _).symm)
  have entry := (congrArg second.frame.entry align).symm.trans (coords.entry q)
  change _ ↔ (markedTowerPhysicalTreeLevelData (.node second.frame second.sources second.children)).shots a _
  exact (shots a (first.frame.entry q)).trans
    (Iff.of_eq (congrArg (fun b => (markedTowerPhysicalTreeLevelData (.node second.frame second.sources second.children)).shots a b) entry.symm))

include coordinates in
theorem marked_tower_allocated_actual_ENTIRE_returned_named_numeric_recursive_contents_recovery :
    markedTowerAllocatedIndependentDecorationReturnedNumericOuter state allocation fresh singleton returns loopless accepted first=
      markedTowerAllocatedIndependentDecorationReturnedNumericOuter state allocation fresh singleton returns loopless accepted second ∧
    markedTowerAllocatedIndependentDecorationReturnedNamedKey state allocation fresh singleton returns loopless accepted first=
      markedTowerAllocatedIndependentDecorationReturnedNamedKey state allocation fresh singleton returns loopless accepted second ∧
    (∀ a n,markedTowerAllocatedIndependentDecorationReturnedNumericSourceRow state allocation fresh singleton returns first a n ↔
      markedTowerAllocatedIndependentDecorationReturnedNumericSourceRow state allocation fresh singleton returns second a n) ∧
    ∃ coords : MarkedTowerPhysicalFrameCoordinates ⟨id,id,fun _ => rfl,fun _ => rfl⟩ first.frame second.frame,
    ∃ shots : (∀ a b,(markedTowerPhysicalTreeLevelData (.node first.frame first.sources first.children)).shots a b ↔
      (markedTowerPhysicalTreeLevelData (.node second.frame second.sources second.children)).shots a b),
      (∀ q,(markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns second).forward (coords.quotient.forward q)=
        (markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns first).forward q) ∧
      (∀ arc : SelfcoreTowerArc first.frame.outer.val,∀ a : SelfcoreTowerCell first.frame.owner arc.val.1,
        (first.sources arc).val a ↔
          (second.sources (markedTowerPhysicalMatchedArc first.frame first.sources first.children
            second.frame second.sources second.children coords shots arc)).val
            ((markedTowerPhysicalMatchedCellLabels coords arc.val.1).forward a)) ∧
      (∀ q fat,∃ otherFat : MarkedTowerPhysicalCellFat second.frame (coords.quotient.forward q),
        MarkedTowerPhysicalTreeCodeCoordinates (first.children q fat)
          (second.children (coords.quotient.forward q) otherFat)
          (protectedOptionLabels (markedTowerPhysicalMatchedCellLabels coords q))) := by
  obtain ⟨coords,shots,names,_,sources,children⟩ :=
    marked_tower_allocated_actual_ENTIRE_named_recursive_recovery state allocation first second coordinates
  exact ⟨marked_tower_allocated_actual_ENTIRE_returned_numeric_outer_class_stability state allocation fresh singleton returns loopless accepted first second coordinates,
    marked_tower_allocated_actual_ENTIRE_returned_FULL_named_key_class_stability state allocation fresh singleton returns loopless accepted first second coordinates,
    marked_tower_allocated_actual_ENTIRE_returned_numeric_source_rows_class_stability state allocation fresh singleton returns first second coordinates,
    coords,shots,fun q => congrArg (markedTowerOriginalReturnedNumericNameLabels state fresh singleton returns).forward (names q),sources,children⟩


include coordinates in
theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_child_edges_class_forward
    (n : MarkedTowerOriginalReturnedNumericName state) (a b : Option state.carrier)
    (edge : markedTowerAllocatedIndependentDecorationReturnedNumericChildEdges state allocation fresh singleton returns first n a b) :
    markedTowerAllocatedIndependentDecorationReturnedNumericChildEdges state allocation fresh singleton returns second n a b := by
  obtain ⟨coords,shots,names,_,_,children⟩ :=
    marked_tower_allocated_actual_ENTIRE_named_recursive_recovery state allocation first second coordinates
  let q := (markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns first).backward n
  have align : coords.quotient.forward q=
      (markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns second).backward n := by
    apply label_iso_injective second.names
    exact (names q).trans ((first.names.right_inverse _).trans (second.names.right_inverse _).symm)
  change ∃ fat : MarkedTowerPhysicalCellFat first.frame q,
    ∃ x y : Option (SelfcoreTowerCell first.frame.owner q),
      x.map Subtype.val=a ∧ y.map Subtype.val=b ∧ markedTowerPhysicalTreeRelation (first.children q fat) x y at edge
  obtain ⟨fat,x,y,hx,hy,edge⟩ := edge
  obtain ⟨otherFat,child⟩ := children q fat
  let labels := protectedOptionLabels (markedTowerPhysicalMatchedCellLabels coords q)
  have retained : ∀ v : Option (SelfcoreTowerCell first.frame.owner q),
      (labels.forward v).map Subtype.val=v.map Subtype.val := by
    intro v
    cases v <;> rfl
  have relation := marked_tower_physical_recursive_code_coordinates_ENTIRE_graph
    (first.children q fat) (second.children (coords.quotient.forward q) otherFat) labels child
  change ∃ fat : MarkedTowerPhysicalCellFat second.frame
    ((markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns second).backward n),
    ∃ x y : Option (SelfcoreTowerCell second.frame.owner
      ((markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns second).backward n)),
      x.map Subtype.val=a ∧ y.map Subtype.val=b ∧ markedTowerPhysicalTreeRelation
        (second.children ((markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns second).backward n) fat) x y
  rw [←align]
  exact ⟨otherFat,labels.forward x,labels.forward y,(retained x).trans hx,(retained y).trans hy,(relation x y).mp edge⟩

include coordinates in
theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_child_edges_class_stability
    (n : MarkedTowerOriginalReturnedNumericName state) (a b : Option state.carrier) :
    markedTowerAllocatedIndependentDecorationReturnedNumericChildEdges state allocation fresh singleton returns first n a b ↔
      markedTowerAllocatedIndependentDecorationReturnedNumericChildEdges state allocation fresh singleton returns second n a b :=
  ⟨marked_tower_allocated_actual_ENTIRE_returned_numeric_child_edges_class_forward state allocation fresh singleton returns first second coordinates n a b,
    marked_tower_allocated_actual_ENTIRE_returned_numeric_child_edges_class_forward state allocation fresh singleton returns second first
      ⟨marked_tower_allocated_actual_ENTIRE_independent_decorations_recursive_coordinates state allocation second first,
        fun a => (coordinates.2 a).symm⟩ n a b⟩

include coordinates in
theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_native_getters_class_recovery :
    markedTowerAllocatedIndependentDecorationReturnedNumericOuter state allocation fresh singleton returns loopless accepted first=
      markedTowerAllocatedIndependentDecorationReturnedNumericOuter state allocation fresh singleton returns loopless accepted second ∧
    markedTowerAllocatedIndependentDecorationReturnedNamedKey state allocation fresh singleton returns loopless accepted first=
      markedTowerAllocatedIndependentDecorationReturnedNamedKey state allocation fresh singleton returns loopless accepted second ∧
    (∀ a n,markedTowerAllocatedIndependentDecorationReturnedNumericSourceRow state allocation fresh singleton returns first a n ↔
      markedTowerAllocatedIndependentDecorationReturnedNumericSourceRow state allocation fresh singleton returns second a n) ∧
    (∀ n a b,markedTowerAllocatedIndependentDecorationReturnedNumericChildEdges state allocation fresh singleton returns first n a b ↔
      markedTowerAllocatedIndependentDecorationReturnedNumericChildEdges state allocation fresh singleton returns second n a b) :=
  ⟨marked_tower_allocated_actual_ENTIRE_returned_numeric_outer_class_stability state allocation fresh singleton returns loopless accepted first second coordinates,
    marked_tower_allocated_actual_ENTIRE_returned_FULL_named_key_class_stability state allocation fresh singleton returns loopless accepted first second coordinates,
    marked_tower_allocated_actual_ENTIRE_returned_numeric_source_rows_class_stability state allocation fresh singleton returns first second coordinates,
    marked_tower_allocated_actual_ENTIRE_returned_numeric_child_edges_class_stability state allocation fresh singleton returns first second coordinates⟩

end NamedPrimitiveClassStability

section NamedNumericClassGetters
variable (state : MarkedStrongState.{u})
variable (allocation : MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks)
variable (fresh : state.carrier)
variable (singleton : ∀ a,markedLevelLabel state a=markedLevelLabel state fresh ↔ a=fresh)
variable (returns : MarkedLevelNativeReturnSpec state (some (markedLevelLabel state fresh)))
variable (loopless : Loopless state.relation) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)

noncomputable def markedTowerAllocatedCompleteDecorationReturnedNumericOuter
    (value : MarkedTowerAllocatedIndependentDecorationFiber state allocation) :=
  Quotient.lift (fun decoration => markedTowerAllocatedIndependentDecorationReturnedNumericOuter state allocation fresh singleton returns loopless accepted decoration)
    (fun first second coords => marked_tower_allocated_actual_ENTIRE_returned_numeric_outer_class_stability
      state allocation fresh singleton returns loopless accepted first second coords) value

noncomputable def markedTowerAllocatedCompleteDecorationReturnedNamedKey
    (value : MarkedTowerAllocatedIndependentDecorationFiber state allocation) :=
  Quotient.lift (fun decoration => markedTowerAllocatedIndependentDecorationReturnedNamedKey state allocation fresh singleton returns loopless accepted decoration)
    (fun first second coords => marked_tower_allocated_actual_ENTIRE_returned_FULL_named_key_class_stability
      state allocation fresh singleton returns loopless accepted first second coords) value

noncomputable def markedTowerAllocatedCompleteDecorationReturnedNumericSources
    (value : MarkedTowerAllocatedIndependentDecorationFiber state allocation) :=
  Quotient.lift (fun decoration => fun a n => markedTowerAllocatedIndependentDecorationReturnedNumericSourceRow state allocation fresh singleton returns decoration a n)
    (fun first second coords => funext (fun a => funext (fun n => propext
      (marked_tower_allocated_actual_ENTIRE_returned_numeric_source_rows_class_stability state allocation fresh singleton returns first second coords a n)))) value


noncomputable def markedTowerAllocatedCompleteDecorationReturnedNumericChildGraphs
    (value : MarkedTowerAllocatedIndependentDecorationFiber state allocation) :=
  Quotient.lift (fun decoration => fun n a b => markedTowerAllocatedIndependentDecorationReturnedNumericChildEdges state allocation fresh singleton returns decoration n a b)
    (fun first second coords => funext (fun n => funext (fun a => funext (fun b => propext
      (marked_tower_allocated_actual_ENTIRE_returned_numeric_child_edges_class_stability state allocation fresh singleton returns first second coords n a b))))) value


theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_projection_native_and_sources
    (value : MarkedTowerAllocatedIndependentDecorationFiber state allocation) :
    LevelCanonicalNamedChildSelection ((markedLevelVertices state).elements.length-1)
      (selectionSize (markedLevelVertices state).elements
        (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame state) state.marks))
      (selectionSize (markedLevelVertices state).elements
        (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state))) true
      (markedTowerAllocatedCompleteDecorationReturnedNamedKey state allocation fresh singleton returns loopless accepted value).1
      (markedTowerAllocatedCompleteDecorationReturnedNamedKey state allocation fresh singleton returns loopless accepted value).2.val
      (markedTowerAllocatedCompleteDecorationReturnedNumericOuter state allocation fresh singleton returns loopless accepted value) ∧
    (∀ n m,(markedTowerAllocatedCompleteDecorationReturnedNumericOuter state allocation fresh singleton returns loopless accepted value).val n m ↔
      ∃ a,((markedTowerAllocatedCompleteDecorationReturnedNumericOwnerLabels state allocation fresh singleton returns loopless accepted).forward value).val a=n ∧
        markedTowerAllocatedCompleteDecorationReturnedNumericSources state allocation fresh singleton returns value a m) := by
  refine Quotient.inductionOn value (fun decoration => ?_)
  exact ⟨marked_tower_allocated_actual_ENTIRE_returned_numeric_FULL_named_selection state allocation fresh singleton returns loopless decoration accepted,
    marked_tower_allocated_actual_ENTIRE_returned_numeric_outer_source_coverage state allocation fresh singleton returns loopless decoration accepted⟩

end NamedNumericClassGetters

theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_class_fresh_source_column
    (state : MarkedStrongState.{u})
    (allocation : MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks)
    (fresh : state.carrier)
    (singleton : ∀ a,markedLevelLabel state a=markedLevelLabel state fresh ↔ a=fresh)
    (returns : MarkedLevelNativeReturnSpec state (some (markedLevelLabel state fresh)))
    (loopless : Loopless state.relation)
    (value : MarkedTowerAllocatedIndependentDecorationFiber state allocation)
    (a : state.carrier) (n : MarkedTowerOriginalReturnedNumericName state)
    (returned : some n=levelNumericInputReturn ((markedLevelVertices state).elements.length-1)
      (selectionSize (markedLevelVertices state).elements (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame state) state.marks))
      (selectionSize (markedLevelVertices state).elements (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state))) true) :
    markedTowerAllocatedCompleteDecorationReturnedNumericSources state allocation fresh singleton returns value a n ↔
      state.relation
        ((markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val.backward a) fresh := by
  refine Quotient.inductionOn value (fun decoration => ?_)
  let global := markedTowerPhysicalAllocationGlobalLabels state.vertices
    (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation
  have actual := marked_tower_allocated_actual_ENTIRE_fresh_shots_are_original_arcs
    state allocation fresh singleton loopless decoration a
  change _ ↔ state.relation (global.val.backward a)
    (global.val.backward (global.val.forward fresh)) at actual
  rw [global.val.left_inverse] at actual
  exact (marked_tower_allocated_actual_ENTIRE_returned_numeric_fresh_source_column
    state allocation fresh singleton returns loopless decoration a n returned).trans actual

theorem marked_tower_original_node_ENTIRE_returned_numeric_projection
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (loopless : Loopless (node.returnState state).relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (allocation : MarkedTowerPhysicalLabelAllocation (node.returnState state).vertices
      (markedTowerOriginalPhysicalLevelFrame (node.returnState state)) (node.returnState state).marks)
    (value : MarkedTowerAllocatedIndependentDecorationFiber (node.returnState state) allocation) :
    let child := node.returnState state
    let singleton := original_tower_return_fresh_fiber state node
    let returns := marked_tower_original_node_ENTIRE_actual_native_return_spec state node
    let joint : child.AllMarksValid ∧ CoreSelfcoreShape child :=
      ⟨original_tower_ENTIRE_node_ALL_marks_valid state accepted.1 node,
        marked_tower_original_node_ENTIRE_derived_return_core state node loopless accepted.2⟩
    LevelCanonicalNamedChildSelection ((markedLevelVertices child).elements.length-1)
      (selectionSize (markedLevelVertices child).elements
        (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame child) child.marks))
      (selectionSize (markedLevelVertices child).elements
        (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame child))) true
      (markedTowerAllocatedCompleteDecorationReturnedNamedKey child allocation none singleton returns loopless joint value).1
      (markedTowerAllocatedCompleteDecorationReturnedNamedKey child allocation none singleton returns loopless joint value).2.val
      (markedTowerAllocatedCompleteDecorationReturnedNumericOuter child allocation none singleton returns loopless joint value) ∧
    (∀ n m,(markedTowerAllocatedCompleteDecorationReturnedNumericOuter child allocation none singleton returns loopless joint value).val n m ↔
      ∃ a,((markedTowerAllocatedCompleteDecorationReturnedNumericOwnerLabels child allocation none singleton returns loopless joint).forward value).val a=n ∧
        markedTowerAllocatedCompleteDecorationReturnedNumericSources child allocation none singleton returns value a m) ∧
    (∀ a n,some n=levelNumericInputReturn ((markedLevelVertices child).elements.length-1)
      (selectionSize (markedLevelVertices child).elements (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame child) child.marks))
      (selectionSize (markedLevelVertices child).elements (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame child))) true →
      (markedTowerAllocatedCompleteDecorationReturnedNumericSources child allocation none singleton returns value a n ↔
        child.relation
          ((markedTowerPhysicalAllocationGlobalLabels child.vertices (markedTowerOriginalPhysicalLevelFrame child) child.marks allocation).val.backward a) none)) := by
  have projection := marked_tower_allocated_actual_ENTIRE_returned_numeric_projection_native_and_sources
    (node.returnState state) allocation none (original_tower_return_fresh_fiber state node)
    (marked_tower_original_node_ENTIRE_actual_native_return_spec state node) loopless
    ⟨original_tower_ENTIRE_node_ALL_marks_valid state accepted.1 node,
      marked_tower_original_node_ENTIRE_derived_return_core state node loopless accepted.2⟩ value
  exact ⟨projection.1,projection.2,fun a n returned =>
    marked_tower_allocated_actual_ENTIRE_returned_numeric_class_fresh_source_column
      (node.returnState state) allocation none (original_tower_return_fresh_fiber state node)
      (marked_tower_original_node_ENTIRE_actual_native_return_spec state node) loopless value a n returned⟩

end ReducibleFlow.Formal

/-! Actual complete numeric source getters recover EVERY original ancestor
minimum-exit stratum, with the free/mandatory partition and native return arc.
This retains independent physical allocations and complete coordinate classes;
finite global native populations and the whole census/PROGRAM remain open. -/
namespace ReducibleFlow.Formal
open Classical
universe u

noncomputable def markedTowerOriginalReturnedNumericFresh
    (state : MarkedStrongState.{u}) (fresh : state.carrier)
    (singleton : ∀ a,markedLevelLabel state a=markedLevelLabel state fresh ↔ a=fresh)
    (returns : MarkedLevelNativeReturnSpec state (some (markedLevelLabel state fresh))) :
    MarkedTowerOriginalReturnedNumericName state :=
  (markedTowerOriginalReturnedNumericNameLabels state fresh singleton returns).forward (markedLevelLabel state fresh)

theorem marked_tower_original_ENTIRE_returned_numeric_fresh_literal
    (state : MarkedStrongState.{u}) (fresh : state.carrier)
    (singleton : ∀ a,markedLevelLabel state a=markedLevelLabel state fresh ↔ a=fresh)
    (returns : MarkedLevelNativeReturnSpec state (some (markedLevelLabel state fresh))) :
    some (markedTowerOriginalReturnedNumericFresh state fresh singleton returns)=
      levelNumericInputReturn ((markedLevelVertices state).elements.length-1)
        (selectionSize (markedLevelVertices state).elements (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame state) state.marks))
        (selectionSize (markedLevelVertices state).elements (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame state))) true :=
  level_named_canonical_input_return (markedLevelVertices state)
    (marked_tower_original_ENTIRE_actual_fresh_slot_colors state fresh singleton returns)
    (markedTowerPhysicalActualNativeChildIndexing (markedTowerOriginalPhysicalLevelFrame state))

section ReturnedClassPhysicalCoordinates
variable (state : MarkedStrongState.{u})
variable (allocation : MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks)
variable (fresh : state.carrier)
variable (singleton : ∀ a,markedLevelLabel state a=markedLevelLabel state fresh ↔ a=fresh)
variable (returns : MarkedLevelNativeReturnSpec state (some (markedLevelLabel state fresh)))
variable (loopless : Loopless state.relation) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
variable (value : MarkedTowerAllocatedIndependentDecorationFiber state allocation)

include loopless in
theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_source_physical_forward
    (a : state.carrier) :
    let labels := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
    markedTowerAllocatedCompleteDecorationReturnedNumericSources state allocation fresh singleton returns value
      (labels.forward a) (markedTowerOriginalReturnedNumericFresh state fresh singleton returns) ↔ state.relation a fresh := by
  let labels := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
  have source := marked_tower_allocated_actual_ENTIRE_returned_numeric_class_fresh_source_column
    state allocation fresh singleton returns loopless value (labels.forward a)
    (markedTowerOriginalReturnedNumericFresh state fresh singleton returns)
    (marked_tower_original_ENTIRE_returned_numeric_fresh_literal state fresh singleton returns)
  exact source.trans (Iff.of_eq (congrArg (fun v : state.carrier => state.relation v fresh) (labels.left_inverse a)))

theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_owner_physical_fibers
    (a b : state.carrier) :
    let labels := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
    let names := (markedTowerAllocatedCompleteDecorationReturnedNumericOwnerLabels state allocation fresh singleton returns loopless accepted).forward value
    names.val (labels.forward a)=names.val (labels.forward b) ↔ markedLevelLabel state a=markedLevelLabel state b := by
  let labels := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
  let level := selfcoreOrderedMarkedLevelLabels state labels
  let names := (markedTowerAllocatedCompleteDecorationReturnedNumericOwnerLabels state allocation fresh singleton returns loopless accepted).forward value
  have own := names.property.2.1 (labels.forward a) (labels.forward b)
  have first := selfcore_ordered_marked_level_ALL_physical_label_coordinates state labels a
  have second := selfcore_ordered_marked_level_ALL_physical_label_coordinates state labels b
  exact own.trans ⟨fun same => label_iso_injective level (first.trans (same.trans second.symm)),
    fun same => first.symm.trans ((congrArg level.forward same).trans second)⟩

theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_outer_fresh_physical_sources
    (a : state.carrier) :
    let labels := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
    let names := (markedTowerAllocatedCompleteDecorationReturnedNumericOwnerLabels state allocation fresh singleton returns loopless accepted).forward value
    (markedTowerAllocatedCompleteDecorationReturnedNumericOuter state allocation fresh singleton returns loopless accepted value).val
      (names.val (labels.forward a)) (markedTowerOriginalReturnedNumericFresh state fresh singleton returns) ↔
        ∃ b,markedLevelLabel state b=markedLevelLabel state a ∧ state.relation b fresh := by
  let labels := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
  let names := (markedTowerAllocatedCompleteDecorationReturnedNumericOwnerLabels state allocation fresh singleton returns loopless accepted).forward value
  have coverage := (marked_tower_allocated_actual_ENTIRE_returned_numeric_projection_native_and_sources
    state allocation fresh singleton returns loopless accepted value).2
      (names.val (labels.forward a)) (markedTowerOriginalReturnedNumericFresh state fresh singleton returns)
  refine coverage.trans ⟨?_,?_⟩
  · rintro ⟨b,owner,source⟩
    have equal := (congrArg names.val (labels.right_inverse b)).trans owner
    have original := (marked_tower_allocated_actual_ENTIRE_returned_numeric_owner_physical_fibers
      state allocation fresh singleton returns loopless accepted value (labels.backward b) a).mp equal
    have actual := (marked_tower_allocated_actual_ENTIRE_returned_numeric_class_fresh_source_column
      state allocation fresh singleton returns loopless value b
      (markedTowerOriginalReturnedNumericFresh state fresh singleton returns)
      (marked_tower_original_ENTIRE_returned_numeric_fresh_literal state fresh singleton returns)).mp source
    exact ⟨labels.backward b,original,actual⟩
  · rintro ⟨b,owner,source⟩
    exact ⟨labels.forward b,
      (marked_tower_allocated_actual_ENTIRE_returned_numeric_owner_physical_fibers
        state allocation fresh singleton returns loopless accepted value b a).mpr owner,
      (marked_tower_allocated_actual_ENTIRE_returned_numeric_source_physical_forward
        state allocation fresh singleton returns loopless value b).mpr source⟩

include loopless in
theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_source_exterior_physical_forward
    (a : state.carrier) :
    let global := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
    (∃ n,markedTowerAllocatedCompleteDecorationReturnedNumericSources state allocation fresh singleton returns value (global.forward a) n) ↔
      ∃ b,markedLevelLabel state a≠markedLevelLabel state b ∧ state.relation a b := by
  refine Quotient.inductionOn value (fun decoration => ?_)
  let global := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
  let target := markedTowerCanonicalAllocatedState state allocation
  let numeric := markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns decoration
  let coords := markedTowerAllocatedIndependentDecorationAllocatedCoordinates state allocation loopless decoration
  let data := markedTowerPhysicalTreeInflationData target.vertices decoration.frame decoration.sources decoration.children decoration.body
  have level := marked_tower_physical_tree_level_data_independent target.vertices decoration.frame decoration.sources decoration.children decoration.body
  have graph : singleEntryInflationRelation data=target.relation :=
    (marked_tower_physical_tree_ENTIRE_independent_inflation target.vertices decoration.frame decoration.sources decoration.children decoration.body).trans decoration.graph
  have owners : ∀ b,coords.quotient.forward (decoration.frame.owner (global.forward b))=markedLevelLabel state b := by
    intro b
    exact (coords.owner (global.forward b)).trans
      ((markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).property b)
  have shots : ∀ b,(markedTowerPhysicalTreeLevelData (.node decoration.frame decoration.sources decoration.children)).shots (global.forward a) b ↔
      target.relation (global.forward a) b ∧ decoration.frame.entry (decoration.frame.owner b)=b ∧
        decoration.frame.entry (decoration.frame.owner (global.forward a))≠decoration.frame.entry (decoration.frame.owner b) := by
    intro b
    exact (Iff.of_eq (congrArg (fun D : TowerPhysicalLevelData state.carrier => D.shots (global.forward a) b) level)).trans
      ((tower_independent_physical_ALL_source_shots_exact decoration.frame.entryIn decoration.frame.root decoration.frame.outer.property.2.1 data (global.forward a) b).trans
        (and_congr (Iff.of_eq (congrFun (congrFun graph (global.forward a)) b)) Iff.rfl))
  change (∃ n,markedTowerAllocatedIndependentDecorationReturnedNumericSourceRow state allocation fresh singleton returns decoration (global.forward a) n) ↔ _
  constructor
  · rintro ⟨n,source⟩
    let b := decoration.frame.entry (numeric.backward n)
    have physical := (shots b).mp source
    have diff : decoration.frame.owner (global.forward a)≠decoration.frame.owner b :=
      fun same => physical.2.2 (congrArg decoration.frame.entry same)
    have inverse := congrArg decoration.frame.owner (global.right_inverse b)
    have before : coords.quotient.forward (decoration.frame.owner b)=markedLevelLabel state (global.backward b) :=
      (congrArg coords.quotient.forward inverse.symm).trans (owners (global.backward b))
    have actual := Eq.mpr (congrArg (target.relation (global.forward a)) (global.right_inverse b)) physical.1
    have original := (transportedRelationIso global state.relation).edge_iff a (global.backward b) |>.mpr actual
    refine ⟨global.backward b,?_,original⟩
    intro same
    exact diff (label_iso_injective coords.quotient ((owners a).trans (same.trans before.symm)))
  · rintro ⟨b,different,edge⟩
    have diff : decoration.frame.owner (global.forward a)≠decoration.frame.owner (global.forward b) := by
      intro same
      exact different ((owners a).symm.trans ((congrArg coords.quotient.forward same).trans (owners b)))
    have actual : target.relation (global.forward a) (global.forward b) :=
      ((transportedRelationIso global state.relation).edge_iff a b).mp edge
    have independent := Eq.mpr (congrFun (congrFun graph (global.forward a)) (global.forward b)) actual
    have entry := single_entry_inflation_common_entry data (global.forward a) (global.forward b) diff independent
    have physical := (shots (global.forward b)).mpr ⟨actual,entry.symm,fun same =>
      diff ((decoration.frame.entryIn _).symm.trans ((congrArg decoration.frame.owner same).trans (decoration.frame.entryIn _)))⟩
    refine ⟨numeric.forward (decoration.frame.owner (global.forward b)),?_⟩
    change (markedTowerPhysicalTreeLevelData (.node decoration.frame decoration.sources decoration.children)).shots (global.forward a)
      (decoration.frame.entry (numeric.backward (numeric.forward (decoration.frame.owner (global.forward b)))))
    exact Eq.mpr (congrArg (fun z => (markedTowerPhysicalTreeLevelData (.node decoration.frame decoration.sources decoration.children)).shots (global.forward a) z)
      ((congrArg decoration.frame.entry (numeric.left_inverse _)).trans entry.symm)) physical

end ReturnedClassPhysicalCoordinates

section InheritedNumericColumns
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)

noncomputable def MarkedTowerOriginalAncestorNumericParent :=
  OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)

variable (loopless : Loopless (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)
variable (allocation : MarkedTowerPhysicalLabelAllocation
  (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices
  (markedTowerOriginalPhysicalLevelFrame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive))
  (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks)
variable (value : MarkedTowerAllocatedIndependentDecorationFiber
  (MarkedTowerOriginalAncestorNumericParent state d ancestor positive) allocation)

noncomputable def markedTowerOriginalAncestorNumericReturnColumn
    (a : {v // ancestor.region (d+1) v}) : Prop :=
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let singleton := original_tower_return_fresh_fiber state (markedTowerOriginalAncestorNode state d ancestor positive)
  let returns := marked_tower_original_node_ENTIRE_actual_native_return_spec state (markedTowerOriginalAncestorNode state d ancestor positive)
  let labels := (markedTowerPhysicalAllocationGlobalLabels parent.vertices
    (markedTowerOriginalPhysicalLevelFrame parent) parent.marks allocation).val
  markedTowerAllocatedCompleteDecorationReturnedNumericSources parent allocation none singleton returns value
    (labels.forward (some (towerAncestorParentSource state d ancestor a)))
    (markedTowerOriginalReturnedNumericFresh parent none singleton returns)

include loopless in
theorem marked_tower_original_ancestor_ENTIRE_numeric_return_column_actual_minimum
    (a : {v // ancestor.region (d+1) v}) :
    markedTowerOriginalAncestorNumericReturnColumn state d ancestor positive allocation value a ↔
      ∃ i,towerPhysicalMinimumExit state ancestor a.val=some i ∧ i.val<d := by
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let singleton := original_tower_return_fresh_fiber state (markedTowerOriginalAncestorNode state d ancestor positive)
  let returns := marked_tower_original_node_ENTIRE_actual_native_return_spec state (markedTowerOriginalAncestorNode state d ancestor positive)
  let labels := (markedTowerPhysicalAllocationGlobalLabels parent.vertices
    (markedTowerOriginalPhysicalLevelFrame parent) parent.marks allocation).val
  have source := marked_tower_allocated_actual_ENTIRE_returned_numeric_class_fresh_source_column
    parent allocation none singleton returns loopless value
    (labels.forward (some (towerAncestorParentSource state d ancestor a)))
    (markedTowerOriginalReturnedNumericFresh parent none singleton returns)
    (marked_tower_original_ENTIRE_returned_numeric_fresh_literal parent none singleton returns)
  change _ ↔ parent.relation (labels.backward (labels.forward (some (towerAncestorParentSource state d ancestor a)))) none at source
  have erase := Iff.of_eq (congrArg (fun v : parent.carrier => parent.relation v none)
    (labels.left_inverse (some (towerAncestorParentSource state d ancestor a))))
  exact source.trans (erase.trans (tower_ancestor_return_free state d ancestor
    (markedTowerOriginalAncestorNode state d ancestor positive).entry
    (towerAncestorParentSource state d ancestor a)).symm)

include loopless in
theorem marked_tower_original_ancestor_ENTIRE_numeric_return_column_individual_stratum
    (i : Fin d) :
    selectionSize (subtypeListing (towerAncestorPhysicalChildren state d ancestor)
      (markedTowerOriginalAncestorNumericReturnColumn state d ancestor positive allocation value)).elements
      (fun a => towerPhysicalMinimumExit state ancestor a.val.val=some i.castSucc)=
        towerAncestorHistogram state d ancestor i.castSucc := by
  have contained : ∀ a : {v // ancestor.region (d+1) v},
      towerPhysicalMinimumExit state ancestor a.val=some i.castSucc →
        markedTowerOriginalAncestorNumericReturnColumn state d ancestor positive allocation value a := by
    intro a found
    exact (marked_tower_original_ancestor_ENTIRE_numeric_return_column_actual_minimum
      state d ancestor positive loopless allocation value a).mpr ⟨i.castSucc,found,i.isLt⟩
  exact contained_selection_size (towerAncestorPhysicalChildren state d ancestor) contained

include loopless in
theorem marked_tower_original_ancestor_ENTIRE_numeric_return_column_histogram_prefix :
    selectionSize (towerAncestorPhysicalChildren state d ancestor).elements
      (markedTowerOriginalAncestorNumericReturnColumn state d ancestor positive allocation value)=
        ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum := by
  symm
  apply (tower_ancestor_histogram_prefix state d ancestor).trans
  apply congrArg (selectionSize (towerAncestorPhysicalChildren state d ancestor).elements)
  funext a
  exact propext (marked_tower_original_ancestor_ENTIRE_numeric_return_column_actual_minimum
    state d ancestor positive loopless allocation value a).symm

noncomputable def markedTowerOriginalAncestorNumericWholeSource
    (a : {v // ancestor.region (d+1) v}) : Prop :=
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let singleton := original_tower_return_fresh_fiber state (markedTowerOriginalAncestorNode state d ancestor positive)
  let returns := marked_tower_original_node_ENTIRE_actual_native_return_spec state (markedTowerOriginalAncestorNode state d ancestor positive)
  let global := (markedTowerPhysicalAllocationGlobalLabels parent.vertices (markedTowerOriginalPhysicalLevelFrame parent) parent.marks allocation).val
  ∃ n,markedTowerAllocatedCompleteDecorationReturnedNumericSources parent allocation none singleton returns value
    (global.forward (some (towerAncestorParentSource state d ancestor a))) n

noncomputable def markedTowerOriginalAncestorNumericMandatoryColumn
    (a : {v // ancestor.region (d+1) v}) : Prop :=
  markedTowerOriginalAncestorNumericWholeSource state d ancestor positive allocation value a ∧
    ¬markedTowerOriginalAncestorNumericReturnColumn state d ancestor positive allocation value a

include loopless in
theorem marked_tower_original_ancestor_ENTIRE_numeric_whole_source_actual_child_exterior
    (a : {v // ancestor.region (d+1) v}) :
    markedTowerOriginalAncestorNumericWholeSource state d ancestor positive allocation value a ↔
      ∃ target,¬towerAncestorReturnChild state d ancestor target ∧
        (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation
          (some (towerAncestorParentSource state d ancestor a)) target := by
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let singleton := original_tower_return_fresh_fiber state node
  let returns := marked_tower_original_node_ENTIRE_actual_native_return_spec state node
  have source := marked_tower_allocated_actual_ENTIRE_returned_numeric_source_exterior_physical_forward
    parent allocation none singleton returns loopless value (some (towerAncestorParentSource state d ancestor a))
  have owner := ((markedTowerAncestorPhysicalChildLabels state d ancestor positive).forward a).property
  refine source.trans ⟨?_,?_⟩
  · rintro ⟨b,different,edge⟩
    refine ⟨b,?_,edge⟩
    intro member
    exact different (owner.trans ((marked_tower_ancestor_ENTIRE_canonical_child_fiber state d ancestor positive b).mp member).symm)
  · rintro ⟨b,outside,edge⟩
    refine ⟨b,?_,edge⟩
    intro same
    exact outside ((marked_tower_ancestor_ENTIRE_canonical_child_fiber state d ancestor positive b).mpr (same.symm.trans owner))

include loopless in
theorem marked_tower_original_ancestor_ENTIRE_numeric_whole_source_actual_minimum
    (a : {v // ancestor.region (d+1) v}) :
    markedTowerOriginalAncestorNumericWholeSource state d ancestor positive allocation value a ↔
      ∃ i,towerPhysicalMinimumExit state ancestor a.val=some i := by
  have exterior := (marked_tower_original_ancestor_ENTIRE_numeric_whole_source_actual_child_exterior
    state d ancestor positive loopless allocation value a).trans
      (tower_ancestor_return_exterior state d ancestor (markedTowerOriginalAncestorNode state d ancestor positive).entry
        (towerAncestorParentSource state d ancestor a))
  have minimum := (tower_physical_minimum_prefix state ancestor a.val (d+1) (by omega)).symm
  exact exterior.trans (minimum.trans ⟨fun ⟨i,found,_⟩ => ⟨i,found⟩,fun ⟨i,found⟩ => ⟨i,found,i.isLt⟩⟩)

include loopless in
theorem marked_tower_original_ancestor_ENTIRE_numeric_mandatory_column_actual_last_minimum
    (a : {v // ancestor.region (d+1) v}) :
    markedTowerOriginalAncestorNumericMandatoryColumn state d ancestor positive allocation value a ↔
      towerPhysicalMinimumExit state ancestor a.val=some ⟨d,by omega⟩ := by
  have whole := marked_tower_original_ancestor_ENTIRE_numeric_whole_source_actual_child_exterior
    state d ancestor positive loopless allocation value a
  have fresh := marked_tower_allocated_actual_ENTIRE_returned_numeric_source_physical_forward
    (MarkedTowerOriginalAncestorNumericParent state d ancestor positive) allocation none
    (original_tower_return_fresh_fiber state (markedTowerOriginalAncestorNode state d ancestor positive))
    (marked_tower_original_node_ENTIRE_actual_native_return_spec state (markedTowerOriginalAncestorNode state d ancestor positive))
    loopless value (some (towerAncestorParentSource state d ancestor a))
  exact (and_congr whole (not_congr fresh)).trans (tower_ancestor_return_mandatory state d ancestor
    (markedTowerOriginalAncestorNode state d ancestor positive).entry (towerAncestorParentSource state d ancestor a)).symm

include loopless in
theorem marked_tower_original_ancestor_ENTIRE_numeric_mandatory_column_last_count :
    selectionSize (towerAncestorPhysicalChildren state d ancestor).elements
      (markedTowerOriginalAncestorNumericMandatoryColumn state d ancestor positive allocation value)=
        towerAncestorHistogram state d ancestor ⟨d,by omega⟩ := by
  apply congrArg (selectionSize (towerAncestorPhysicalChildren state d ancestor).elements)
  funext a
  exact propext (marked_tower_original_ancestor_ENTIRE_numeric_mandatory_column_actual_last_minimum
    state d ancestor positive loopless allocation value a)

include loopless in
theorem marked_tower_original_ancestor_ENTIRE_numeric_source_ALL_stratum_counts
    (i : Fin (d+1)) :
    selectionSize (subtypeListing (towerAncestorPhysicalChildren state d ancestor)
      (markedTowerOriginalAncestorNumericWholeSource state d ancestor positive allocation value)).elements
      (fun a => towerPhysicalMinimumExit state ancestor a.val.val=some i)=
        towerAncestorHistogram state d ancestor i := by
  have contained : ∀ a : {v // ancestor.region (d+1) v},
      towerPhysicalMinimumExit state ancestor a.val=some i →
        markedTowerOriginalAncestorNumericWholeSource state d ancestor positive allocation value a := by
    intro a found
    exact (marked_tower_original_ancestor_ENTIRE_numeric_whole_source_actual_minimum
      state d ancestor positive loopless allocation value a).mpr ⟨i,found⟩
  exact contained_selection_size (towerAncestorPhysicalChildren state d ancestor) contained

include loopless in
theorem marked_tower_original_ancestor_ENTIRE_numeric_source_free_mandatory_partition
    (a : {v // ancestor.region (d+1) v}) :
    markedTowerOriginalAncestorNumericWholeSource state d ancestor positive allocation value a ↔
      markedTowerOriginalAncestorNumericReturnColumn state d ancestor positive allocation value a ∨
        markedTowerOriginalAncestorNumericMandatoryColumn state d ancestor positive allocation value a := by
  constructor
  · intro whole
    by_cases free : markedTowerOriginalAncestorNumericReturnColumn state d ancestor positive allocation value a
    · exact Or.inl free
    · exact Or.inr ⟨whole,free⟩
  · rintro (free | mandatory)
    · obtain ⟨i,found,_⟩ := (marked_tower_original_ancestor_ENTIRE_numeric_return_column_actual_minimum
        state d ancestor positive loopless allocation value a).mp free
      exact (marked_tower_original_ancestor_ENTIRE_numeric_whole_source_actual_minimum
        state d ancestor positive loopless allocation value a).mpr ⟨i,found⟩
    · exact mandatory.1

include loopless in
theorem marked_tower_original_ancestor_ENTIRE_numeric_whole_source_free_plus_mandatory_count :
    selectionSize (towerAncestorPhysicalChildren state d ancestor).elements
      (markedTowerOriginalAncestorNumericWholeSource state d ancestor positive allocation value)=
        ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum+
          towerAncestorHistogram state d ancestor ⟨d,by omega⟩ := by
  have split := selection_size_test_partition (towerAncestorPhysicalChildren state d ancestor).elements
    (markedTowerOriginalAncestorNumericWholeSource state d ancestor positive allocation value)
    (markedTowerOriginalAncestorNumericReturnColumn state d ancestor positive allocation value)
  have mandatory : (fun a => ¬markedTowerOriginalAncestorNumericReturnColumn state d ancestor positive allocation value a ∧
      markedTowerOriginalAncestorNumericWholeSource state d ancestor positive allocation value a)=
      markedTowerOriginalAncestorNumericMandatoryColumn state d ancestor positive allocation value := by
    funext a
    exact propext and_comm
  have free : (fun a => markedTowerOriginalAncestorNumericReturnColumn state d ancestor positive allocation value a ∧
      markedTowerOriginalAncestorNumericWholeSource state d ancestor positive allocation value a)=
      markedTowerOriginalAncestorNumericReturnColumn state d ancestor positive allocation value := by
    funext a
    apply propext
    exact ⟨fun h => h.1,fun h => ⟨h,(marked_tower_original_ancestor_ENTIRE_numeric_source_free_mandatory_partition
      state d ancestor positive loopless allocation value a).mpr (Or.inl h)⟩⟩
  rw [mandatory,free,
    marked_tower_original_ancestor_ENTIRE_numeric_mandatory_column_last_count state d ancestor positive loopless allocation value,
    marked_tower_original_ancestor_ENTIRE_numeric_return_column_histogram_prefix state d ancestor positive loopless allocation value] at split
  exact split.trans (Nat.add_comm _ _)

variable (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)

noncomputable def markedTowerOriginalAncestorNumericOuterReturnArc : Prop :=
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let singleton := original_tower_return_fresh_fiber state node
  let returns := marked_tower_original_node_ENTIRE_actual_native_return_spec state node
  let joint : parent.AllMarksValid ∧ CoreSelfcoreShape parent :=
    ⟨original_tower_ENTIRE_node_ALL_marks_valid state accepted.1 node,
      marked_tower_original_node_ENTIRE_derived_return_core state node loopless accepted.2⟩
  let labels := (markedTowerPhysicalAllocationGlobalLabels parent.vertices
    (markedTowerOriginalPhysicalLevelFrame parent) parent.marks allocation).val
  let names := (markedTowerAllocatedCompleteDecorationReturnedNumericOwnerLabels parent allocation none singleton returns loopless joint).forward value
  (markedTowerAllocatedCompleteDecorationReturnedNumericOuter parent allocation none singleton returns loopless joint value).val
    (names.val (labels.forward (markedLevelEntry parent (markedTowerAncestorCanonicalChild state d ancestor positive))))
    (markedTowerOriginalReturnedNumericFresh parent none singleton returns)

theorem marked_tower_original_ancestor_ENTIRE_numeric_outer_return_arc_histogram_prefix :
    markedTowerOriginalAncestorNumericOuterReturnArc state d ancestor positive loopless allocation value accepted ↔
      0<((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum := by
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let singleton := original_tower_return_fresh_fiber state node
  let returns := marked_tower_original_node_ENTIRE_actual_native_return_spec state node
  let joint : parent.AllMarksValid ∧ CoreSelfcoreShape parent :=
    ⟨original_tower_ENTIRE_node_ALL_marks_valid state accepted.1 node,
      marked_tower_original_node_ENTIRE_derived_return_core state node loopless accepted.2⟩
  let q := markedTowerAncestorCanonicalChild state d ancestor positive
  let physical := markedTowerAncestorPhysicalChildLabels state d ancestor positive
  have graph := marked_tower_allocated_actual_ENTIRE_returned_numeric_outer_fresh_physical_sources
    parent allocation none singleton returns loopless joint value (markedLevelEntry parent q)
  have population : (∃ b,markedLevelLabel parent b=markedLevelLabel parent (markedLevelEntry parent q) ∧ parent.relation b none) ↔
      ∃ a : {v // ancestor.region (d+1) v},markedTowerOriginalAncestorNumericReturnColumn state d ancestor positive allocation value a := by
    constructor
    · rintro ⟨b,owner,edge⟩
      let cell : SelfcoreTowerCell (markedLevelLabel parent) q := ⟨b,owner.trans (marked_level_entry_spec parent q).1⟩
      let a := physical.backward cell
      have retained : parent.relation (physical.forward a).val none :=
        Eq.mpr (congrArg (fun z : SelfcoreTowerCell (markedLevelLabel parent) q => parent.relation z.val none)
          (physical.right_inverse cell)) edge
      exact ⟨a,(marked_tower_allocated_actual_ENTIRE_returned_numeric_source_physical_forward
        parent allocation none singleton returns loopless value (some (towerAncestorParentSource state d ancestor a))).mpr retained⟩
    · rintro ⟨a,column⟩
      refine ⟨(physical.forward a).val,(physical.forward a).property.trans (marked_level_entry_spec parent q).1.symm,?_⟩
      exact (marked_tower_allocated_actual_ENTIRE_returned_numeric_source_physical_forward
        parent allocation none singleton returns loopless value (some (towerAncestorParentSource state d ancestor a))).mp column
  have nonempty := selection_size_positive_iff_exists (towerAncestorPhysicalChildren state d ancestor)
    (markedTowerOriginalAncestorNumericReturnColumn state d ancestor positive allocation value)
  have count := marked_tower_original_ancestor_ENTIRE_numeric_return_column_histogram_prefix
    state d ancestor positive loopless allocation value
  exact graph.trans (population.trans (nonempty.symm.trans (Iff.of_eq (congrArg (fun n : Nat => 0<n) count))))

theorem marked_tower_original_ancestor_ENTIRE_numeric_FULL_source_histogram_interface :
    (∀ a : {v // ancestor.region (d+1) v},
      markedTowerOriginalAncestorNumericWholeSource state d ancestor positive allocation value a ↔
        ∃ i,towerPhysicalMinimumExit state ancestor a.val=some i) ∧
    (∀ i : Fin (d+1),selectionSize (subtypeListing (towerAncestorPhysicalChildren state d ancestor)
      (markedTowerOriginalAncestorNumericWholeSource state d ancestor positive allocation value)).elements
      (fun a => towerPhysicalMinimumExit state ancestor a.val.val=some i)=
        towerAncestorHistogram state d ancestor i) ∧
    (∀ i : Fin d,selectionSize (subtypeListing (towerAncestorPhysicalChildren state d ancestor)
      (markedTowerOriginalAncestorNumericReturnColumn state d ancestor positive allocation value)).elements
      (fun a => towerPhysicalMinimumExit state ancestor a.val.val=some i.castSucc)=
        towerAncestorHistogram state d ancestor i.castSucc) ∧
    selectionSize (towerAncestorPhysicalChildren state d ancestor).elements
      (markedTowerOriginalAncestorNumericReturnColumn state d ancestor positive allocation value)=
        ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum ∧
    (∀ a : {v // ancestor.region (d+1) v},
      markedTowerOriginalAncestorNumericMandatoryColumn state d ancestor positive allocation value a ↔
        towerPhysicalMinimumExit state ancestor a.val=some ⟨d,by omega⟩) ∧
    selectionSize (towerAncestorPhysicalChildren state d ancestor).elements
      (markedTowerOriginalAncestorNumericMandatoryColumn state d ancestor positive allocation value)=
        towerAncestorHistogram state d ancestor ⟨d,by omega⟩ ∧
    selectionSize (towerAncestorPhysicalChildren state d ancestor).elements
      (markedTowerOriginalAncestorNumericWholeSource state d ancestor positive allocation value)=
        ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum+
          towerAncestorHistogram state d ancestor ⟨d,by omega⟩ ∧
    (markedTowerOriginalAncestorNumericOuterReturnArc state d ancestor positive loopless allocation value accepted ↔
      0<((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum) :=
  ⟨marked_tower_original_ancestor_ENTIRE_numeric_whole_source_actual_minimum state d ancestor positive loopless allocation value,
    marked_tower_original_ancestor_ENTIRE_numeric_source_ALL_stratum_counts state d ancestor positive loopless allocation value,
    marked_tower_original_ancestor_ENTIRE_numeric_return_column_individual_stratum state d ancestor positive loopless allocation value,
    marked_tower_original_ancestor_ENTIRE_numeric_return_column_histogram_prefix state d ancestor positive loopless allocation value,
    marked_tower_original_ancestor_ENTIRE_numeric_mandatory_column_actual_last_minimum state d ancestor positive loopless allocation value,
    marked_tower_original_ancestor_ENTIRE_numeric_mandatory_column_last_count state d ancestor positive loopless allocation value,
    marked_tower_original_ancestor_ENTIRE_numeric_whole_source_free_plus_mandatory_count state d ancestor positive loopless allocation value,
    marked_tower_original_ancestor_ENTIRE_numeric_outer_return_arc_histogram_prefix state d ancestor positive loopless allocation value accepted⟩

end InheritedNumericColumns
end ReducibleFlow.Formal

/-! Complete actual numeric child fresh-shooter populations, every original
ancestor histogram stratum, and literal FULL degree/return/q getters through
independent physical allocations. Fat recursive children and singleton cells
are retained separately. Whole native population/count/PROGRAM remain open. -/
namespace ReducibleFlow.Formal
open Classical
universe u
section ActualChildShooters
variable (state : MarkedStrongState.{u})
variable (allocation : MarkedTowerPhysicalLabelAllocation state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks)
variable (fresh : state.carrier)
variable (singleton : ∀ a,markedLevelLabel state a=markedLevelLabel state fresh ↔ a=fresh)
variable (returns : MarkedLevelNativeReturnSpec state (some (markedLevelLabel state fresh)))
variable (loopless : Loopless state.relation) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
variable (decoration : MarkedTowerAllocatedIndependentTreeDecoration state allocation)

noncomputable def markedTowerAllocatedIndependentDecorationOriginalPhysicalCoordinates :
    MarkedTowerPhysicalFrameCoordinates
      (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val.symm
      decoration.frame (markedTowerOriginalPhysicalLevelFrame state) := by
  let global := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
  let coords := markedTowerAllocatedIndependentDecorationAllocatedCoordinates state allocation loopless decoration
  refine ⟨coords.quotient,coords.root,?_,?_⟩
  · intro a
    exact (coords.owner a).trans ((congrArg allocation.owner (global.right_inverse a)).symm.trans
      ((markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).property (global.backward a)))
  · intro q
    apply label_iso_injective global
    exact (marked_tower_physical_ENTIRE_allocation_global_entry state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation
      (coords.quotient.forward q)).trans ((coords.entry q).trans (global.right_inverse _).symm)

theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_child_fresh_shooter
    (a : state.carrier) :
    let numeric := markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns decoration
    markedTowerAllocatedIndependentDecorationReturnedNumericChildEdges state allocation fresh singleton returns decoration
      (numeric.forward (decoration.frame.owner a)) (some a) none ↔
        MarkedTowerPhysicalCellFat decoration.frame (decoration.frame.owner a) ∧
          ∃ b,decoration.frame.owner b≠decoration.frame.owner a ∧
            (markedTowerCanonicalAllocatedState state allocation).relation a b := by
  let numeric := markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns decoration
  have actual := marked_tower_allocated_actual_ENTIRE_returned_numeric_child_graphs_are_actual_returns
    state allocation fresh singleton returns decoration (numeric.forward (decoration.frame.owner a)) (some a) none
  change _ ↔ ∃ fat : MarkedTowerPhysicalCellFat decoration.frame (numeric.backward (numeric.forward (decoration.frame.owner a))),
    ∃ x y : Option (SelfcoreTowerCell decoration.frame.owner (numeric.backward (numeric.forward (decoration.frame.owner a)))),
      x.map Subtype.val=some a ∧ y.map Subtype.val=none ∧
        returnRelation (markedTowerCanonicalAllocatedState state allocation).relation
          (fun v => decoration.frame.owner v=numeric.backward (numeric.forward (decoration.frame.owner a)))
          ⟨decoration.frame.entry _,decoration.frame.entryIn _⟩ x y at actual
  rw [numeric.left_inverse] at actual
  refine actual.trans ⟨?_,?_⟩
  · rintro ⟨fat,x,y,hx,hy,edge⟩
    cases x with
    | none => cases hx
    | some x =>
      cases y with
      | some y => cases hy
      | none =>
        have same := Option.some.inj hx
        obtain ⟨b,outside,edge⟩ := edge
        exact ⟨fat,b,outside,same ▸ edge⟩
  · rintro ⟨fat,b,outside,edge⟩
    exact ⟨fat,some ⟨a,rfl⟩,none,rfl,rfl,b,outside,edge⟩

variable (value : MarkedTowerAllocatedIndependentDecorationFiber state allocation)

theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_class_child_fresh_source_population
    (a : state.carrier) :
    let global := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
    let names := (markedTowerAllocatedCompleteDecorationReturnedNumericOwnerLabels state allocation fresh singleton returns loopless accepted).forward value
    markedTowerAllocatedCompleteDecorationReturnedNumericChildGraphs state allocation fresh singleton returns value
      (names.val (global.forward a)) (some (global.forward a)) none ↔
        MarkedTowerPhysicalCellFat (markedTowerOriginalPhysicalLevelFrame state) (markedLevelLabel state a) ∧
          ∃ n,markedTowerAllocatedCompleteDecorationReturnedNumericSources state allocation fresh singleton returns value (global.forward a) n := by
  refine Quotient.inductionOn value (fun decoration => ?_)
  let global := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
  let numeric := markedTowerAllocatedIndependentDecorationReturnedNumericSlots state allocation fresh singleton returns decoration
  let coords := markedTowerAllocatedIndependentDecorationOriginalPhysicalCoordinates state allocation loopless decoration
  have raw := marked_tower_allocated_actual_ENTIRE_returned_numeric_child_fresh_shooter
    state allocation fresh singleton returns decoration (global.forward a)
  have fat := marked_tower_physical_matched_ALL_fat_cells coords (decoration.frame.owner (global.forward a))
  have owner := (coords.owner (global.forward a)).trans (congrArg (markedLevelLabel state) (global.left_inverse a))
  have physicalFat := fat.trans (Iff.of_eq (congrArg (MarkedTowerPhysicalCellFat (markedTowerOriginalPhysicalLevelFrame state)) owner))
  have exterior : (∃ b,decoration.frame.owner b≠decoration.frame.owner (global.forward a) ∧
      (markedTowerCanonicalAllocatedState state allocation).relation (global.forward a) b) ↔
        ∃ b,markedLevelLabel state a≠markedLevelLabel state b ∧ state.relation a b := by
    constructor
    · rintro ⟨b,different,edge⟩
      have actual := Eq.mpr (congrArg ((markedTowerCanonicalAllocatedState state allocation).relation (global.forward a)) (global.right_inverse b)) edge
      have original := ((transportedRelationIso global state.relation).edge_iff a (global.backward b)).mpr actual
      refine ⟨global.backward b,?_,original⟩
      intro same
      exact different (label_iso_injective coords.quotient ((coords.owner b).trans (same.symm.trans owner.symm)))
    · rintro ⟨b,different,edge⟩
      refine ⟨global.forward b,?_,((transportedRelationIso global state.relation).edge_iff a b).mp edge⟩
      intro same
      have other := (coords.owner (global.forward b)).trans (congrArg (markedLevelLabel state) (global.left_inverse b))
      exact different (owner.symm.trans ((congrArg coords.quotient.forward same.symm).trans other))
  have source := marked_tower_allocated_actual_ENTIRE_returned_numeric_source_exterior_physical_forward
    state allocation fresh singleton returns loopless (Quotient.mk (markedTowerAllocatedIndependentDecorationSetoid state allocation) decoration) a
  change markedTowerAllocatedIndependentDecorationReturnedNumericChildEdges state allocation fresh singleton returns decoration
    (numeric.forward (decoration.frame.owner (global.forward a))) (some (global.forward a)) none ↔ _
  exact raw.trans (and_congr physicalFat (exterior.trans source.symm))

theorem marked_tower_allocated_actual_ENTIRE_returned_numeric_class_child_color
    (a : state.carrier) :
    let global := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
    let names := (markedTowerAllocatedCompleteDecorationReturnedNumericOwnerLabels state allocation fresh singleton returns loopless accepted).forward value
    LevelNumericInputChild (names.val (global.forward a)) ↔
      MarkedTowerPhysicalCellFat (markedTowerOriginalPhysicalLevelFrame state) (markedLevelLabel state a) := by
  refine Quotient.inductionOn value (fun decoration => ?_)
  let global := (markedTowerPhysicalAllocationGlobalLabels state.vertices (markedTowerOriginalPhysicalLevelFrame state) state.marks allocation).val
  let coords := markedTowerAllocatedIndependentDecorationOriginalPhysicalCoordinates state allocation loopless decoration
  let q := decoration.frame.owner (global.forward a)
  have owner := (coords.owner (global.forward a)).trans (congrArg (markedLevelLabel state) (global.left_inverse a))
  have fat := (marked_tower_physical_matched_ALL_fat_cells coords q).trans
    (Iff.of_eq (congrArg (MarkedTowerPhysicalCellFat (markedTowerOriginalPhysicalLevelFrame state)) owner))
  have slots : markedTowerPhysicalChildSlots decoration.frame q ↔ MarkedTowerPhysicalCellFat decoration.frame q := by
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_,h⟩
      intro same
      obtain ⟨x,y,hx,hy,ne⟩ := h
      exact ne ((decoration.frame.singletonRoot x (hx.trans same)).trans (decoration.frame.singletonRoot y (hy.trans same)).symm)
  change LevelNumericInputChild ((markedTowerOriginalReturnedNumericNameLabels state fresh singleton returns).forward (decoration.names.forward q)) ↔ _
  exact (level_named_canonical_input_children _ _ _ _).trans
    ((marked_tower_allocated_actual_ENTIRE_decoration_named_child_slots state allocation loopless decoration q).trans (slots.trans fat))

end ActualChildShooters

section AncestorNumericChildShooters
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (loopless : Loopless (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)
variable (allocation : MarkedTowerPhysicalLabelAllocation
  (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices
  (markedTowerOriginalPhysicalLevelFrame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive))
  (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks)
variable (value : MarkedTowerAllocatedIndependentDecorationFiber
  (MarkedTowerOriginalAncestorNumericParent state d ancestor positive) allocation)
variable (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)

include loopless accepted in
theorem markedTowerOriginalAncestorNumericJoint :
    (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).AllMarksValid ∧
      CoreSelfcoreShape (MarkedTowerOriginalAncestorNumericParent state d ancestor positive) :=
  ⟨original_tower_ENTIRE_node_ALL_marks_valid state accepted.1 (markedTowerOriginalAncestorNode state d ancestor positive),
    marked_tower_original_node_ENTIRE_derived_return_core state (markedTowerOriginalAncestorNode state d ancestor positive) loopless accepted.2⟩

noncomputable def markedTowerOriginalAncestorNumericChildName :=
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let singleton := original_tower_return_fresh_fiber state node
  let returns := marked_tower_original_node_ENTIRE_actual_native_return_spec state node
  let labels := (markedTowerPhysicalAllocationGlobalLabels parent.vertices (markedTowerOriginalPhysicalLevelFrame parent) parent.marks allocation).val
  let names := (markedTowerAllocatedCompleteDecorationReturnedNumericOwnerLabels parent allocation none singleton returns loopless
    (markedTowerOriginalAncestorNumericJoint state d ancestor positive loopless accepted)).forward value
  names.val (labels.forward (markedLevelEntry parent (markedTowerAncestorCanonicalChild state d ancestor positive)))

noncomputable def markedTowerOriginalAncestorNumericChildFreshShooter
    (a : {v // ancestor.region (d+1) v}) : Prop :=
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let singleton := original_tower_return_fresh_fiber state node
  let returns := marked_tower_original_node_ENTIRE_actual_native_return_spec state node
  let labels := (markedTowerPhysicalAllocationGlobalLabels parent.vertices (markedTowerOriginalPhysicalLevelFrame parent) parent.marks allocation).val
  markedTowerAllocatedCompleteDecorationReturnedNumericChildGraphs parent allocation none singleton returns value
    (markedTowerOriginalAncestorNumericChildName state d ancestor positive loopless allocation value accepted)
    (some (labels.forward (some (towerAncestorParentSource state d ancestor a)))) none

noncomputable def MarkedTowerOriginalAncestorNumericChildFat : Prop :=
  MarkedTowerPhysicalCellFat (markedTowerOriginalPhysicalLevelFrame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive))
    (markedTowerAncestorCanonicalChild state d ancestor positive)

theorem marked_tower_original_ancestor_ENTIRE_numeric_child_fresh_shooter_actual_population
    (a : {v // ancestor.region (d+1) v}) :
    markedTowerOriginalAncestorNumericChildFreshShooter state d ancestor positive loopless allocation value accepted a ↔
      MarkedTowerOriginalAncestorNumericChildFat state d ancestor positive ∧
        markedTowerOriginalAncestorNumericWholeSource state d ancestor positive allocation value a := by
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let singleton := original_tower_return_fresh_fiber state node
  let returns := marked_tower_original_node_ENTIRE_actual_native_return_spec state node
  let joint := markedTowerOriginalAncestorNumericJoint state d ancestor positive loopless accepted
  let global := (markedTowerPhysicalAllocationGlobalLabels parent.vertices (markedTowerOriginalPhysicalLevelFrame parent) parent.marks allocation).val
  let names := (markedTowerAllocatedCompleteDecorationReturnedNumericOwnerLabels parent allocation none singleton returns loopless joint).forward value
  let source := some (towerAncestorParentSource state d ancestor a)
  let q := markedTowerAncestorCanonicalChild state d ancestor positive
  have own : markedLevelLabel parent source=q := ((markedTowerAncestorPhysicalChildLabels state d ancestor positive).forward a).property
  have same : names.val (global.forward (markedLevelEntry parent q))=names.val (global.forward source) :=
    (marked_tower_allocated_actual_ENTIRE_returned_numeric_owner_physical_fibers parent allocation none singleton returns loopless joint value _ _).mpr
      ((marked_level_entry_spec parent q).1.trans own.symm)
  have actual := marked_tower_allocated_actual_ENTIRE_returned_numeric_class_child_fresh_source_population
    parent allocation none singleton returns loopless joint value source
  change markedTowerAllocatedCompleteDecorationReturnedNumericChildGraphs parent allocation none singleton returns value
    (names.val (global.forward (markedLevelEntry parent q))) (some (global.forward source)) none ↔ _
  rw [same]
  exact actual.trans (and_congr (Iff.of_eq (congrArg (MarkedTowerPhysicalCellFat (markedTowerOriginalPhysicalLevelFrame parent)) own)) Iff.rfl)

theorem marked_tower_original_ancestor_ENTIRE_numeric_child_fresh_shooter_ALL_strata
    (fat : MarkedTowerOriginalAncestorNumericChildFat state d ancestor positive)
    (i : Fin (d+1)) :
    selectionSize (subtypeListing (towerAncestorPhysicalChildren state d ancestor)
      (markedTowerOriginalAncestorNumericChildFreshShooter state d ancestor positive loopless allocation value accepted)).elements
      (fun a => towerPhysicalMinimumExit state ancestor a.val.val=some i)=towerAncestorHistogram state d ancestor i := by
  have contained : ∀ a : {v // ancestor.region (d+1) v},towerPhysicalMinimumExit state ancestor a.val=some i →
      markedTowerOriginalAncestorNumericChildFreshShooter state d ancestor positive loopless allocation value accepted a := by
    intro a found
    exact (marked_tower_original_ancestor_ENTIRE_numeric_child_fresh_shooter_actual_population state d ancestor positive loopless allocation value accepted a).mpr
      ⟨fat,(marked_tower_original_ancestor_ENTIRE_numeric_whole_source_actual_minimum state d ancestor positive loopless allocation value a).mpr ⟨i,found⟩⟩
  exact contained_selection_size (towerAncestorPhysicalChildren state d ancestor) contained

theorem marked_tower_original_ancestor_ENTIRE_numeric_child_fresh_shooter_count :
    selectionSize (towerAncestorPhysicalChildren state d ancestor).elements
      (markedTowerOriginalAncestorNumericChildFreshShooter state d ancestor positive loopless allocation value accepted)=
        if MarkedTowerOriginalAncestorNumericChildFat state d ancestor positive then
          ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum+
            towerAncestorHistogram state d ancestor ⟨d,by omega⟩ else 0 := by
  by_cases fat : MarkedTowerOriginalAncestorNumericChildFat state d ancestor positive
  · rw [ite_eq_left fat]
    have same : markedTowerOriginalAncestorNumericChildFreshShooter state d ancestor positive loopless allocation value accepted=
        markedTowerOriginalAncestorNumericWholeSource state d ancestor positive allocation value := by
      funext a
      exact propext ((marked_tower_original_ancestor_ENTIRE_numeric_child_fresh_shooter_actual_population state d ancestor positive loopless allocation value accepted a).trans
        ⟨fun h => h.2,fun h => ⟨fat,h⟩⟩)
    rw [same]
    exact marked_tower_original_ancestor_ENTIRE_numeric_whole_source_free_plus_mandatory_count state d ancestor positive loopless allocation value
  · rw [ite_eq_right fat]
    exact (selection_size_zero_iff_absent (towerAncestorPhysicalChildren state d ancestor) _).mpr
      (fun a h => fat ((marked_tower_original_ancestor_ENTIRE_numeric_child_fresh_shooter_actual_population state d ancestor positive loopless allocation value accepted a).mp h).1)

theorem marked_tower_original_ancestor_ENTIRE_numeric_child_name_is_child
    (fat : MarkedTowerOriginalAncestorNumericChildFat state d ancestor positive) :
    LevelNumericInputChild (markedTowerOriginalAncestorNumericChildName state d ancestor positive loopless allocation value accepted) := by
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let q := markedTowerAncestorCanonicalChild state d ancestor positive
  apply (marked_tower_allocated_actual_ENTIRE_returned_numeric_class_child_color parent allocation none
    (original_tower_return_fresh_fiber state node) (marked_tower_original_node_ENTIRE_actual_native_return_spec state node) loopless
    (markedTowerOriginalAncestorNumericJoint state d ancestor positive loopless accepted) value (markedLevelEntry parent q)).mpr
  exact Eq.mpr (congrArg (MarkedTowerPhysicalCellFat (markedTowerOriginalPhysicalLevelFrame parent)) (marked_level_entry_spec parent q).1) fat

noncomputable def markedTowerOriginalAncestorNumericNamedKey :=
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  markedTowerAllocatedCompleteDecorationReturnedNamedKey parent allocation none
    (original_tower_return_fresh_fiber state node) (marked_tower_original_node_ENTIRE_actual_native_return_spec state node)
    loopless (markedTowerOriginalAncestorNumericJoint state d ancestor positive loopless accepted) value

noncomputable def markedTowerOriginalAncestorNumericChildNonReturnTargets : Nat :=
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let singleton := original_tower_return_fresh_fiber state node
  let returns := marked_tower_original_node_ENTIRE_actual_native_return_spec state node
  let names := (markedTowerAllocatedCompleteDecorationReturnedNumericOwnerLabels parent allocation none singleton returns loopless
    (markedTowerOriginalAncestorNumericJoint state d ancestor positive loopless accepted)).forward value
  selectionSize (levelNumericInputListing ((markedLevelVertices parent).elements.length-1)
    (selectionSize (markedLevelVertices parent).elements (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame parent) parent.marks))
    (selectionSize (markedLevelVertices parent).elements (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame parent))) true).elements
    (fun target => some (markedTowerOriginalReturnedNumericFresh parent none singleton returns)≠some target ∧
      ∃ a : parent.carrier,names.val a=markedTowerOriginalAncestorNumericChildName state d ancestor positive loopless allocation value accepted ∧
        markedTowerAllocatedCompleteDecorationReturnedNumericSources parent allocation none singleton returns value a target)

noncomputable def markedTowerOriginalAncestorNumericReturnSourceOwnerCount : Nat :=
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let singleton := original_tower_return_fresh_fiber state node
  let returns := marked_tower_original_node_ENTIRE_actual_native_return_spec state node
  let names := (markedTowerAllocatedCompleteDecorationReturnedNumericOwnerLabels parent allocation none singleton returns loopless
    (markedTowerOriginalAncestorNumericJoint state d ancestor positive loopless accepted)).forward value
  selectionSize (levelNumericInputListing ((markedLevelVertices parent).elements.length-1)
    (selectionSize (markedLevelVertices parent).elements (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame parent) parent.marks))
    (selectionSize (markedLevelVertices parent).elements (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame parent))) true).elements
    (fun source => ∃ a : parent.carrier,names.val a=source ∧
      markedTowerAllocatedCompleteDecorationReturnedNumericSources parent allocation none singleton returns value a
        (markedTowerOriginalReturnedNumericFresh parent none singleton returns))

theorem marked_tower_original_ancestor_ENTIRE_numeric_FULL_child_key_actual_sources
    (fat : MarkedTowerOriginalAncestorNumericChildFat state d ancestor positive) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let key := markedTowerOriginalAncestorNumericNamedKey state d ancestor positive loopless allocation value accepted
    (∃ i : Fin (selectionSize (markedLevelVertices parent).elements (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame parent))),
      markedTowerOriginalAncestorNumericChildName state d ancestor positive loopless allocation value accepted=
        levelNumericChildVertex ((markedLevelVertices parent).elements.length-1)
          (selectionSize (markedLevelVertices parent).elements (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame parent) parent.marks))
          (selectionSize (markedLevelVertices parent).elements (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame parent))) true i ∧
      ((key.1 i).2=true ↔ 0<((finListing d).elements.map (fun j => towerAncestorHistogram state d ancestor j.castSucc)).sum) ∧
      (key.1 i).1.val=markedTowerOriginalAncestorNumericChildNonReturnTargets state d ancestor positive loopless allocation value accepted+
        bitValue ((key.1 i).2)) ∧
    key.2.val=markedTowerOriginalAncestorNumericReturnSourceOwnerCount state d ancestor positive loopless allocation value accepted := by
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let node := markedTowerOriginalAncestorNode state d ancestor positive
  let singleton := original_tower_return_fresh_fiber state node
  let returns := marked_tower_original_node_ENTIRE_actual_native_return_spec state node
  let joint := markedTowerOriginalAncestorNumericJoint state d ancestor positive loopless accepted
  let names := (markedTowerAllocatedCompleteDecorationReturnedNumericOwnerLabels parent allocation none singleton returns loopless joint).forward value
  let key := markedTowerOriginalAncestorNumericNamedKey state d ancestor positive loopless allocation value accepted
  let outer := markedTowerAllocatedCompleteDecorationReturnedNumericOuter parent allocation none singleton returns loopless joint value
  let numericListing := levelNumericInputListing ((markedLevelVertices parent).elements.length-1)
    (selectionSize (markedLevelVertices parent).elements (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame parent) parent.marks))
    (selectionSize (markedLevelVertices parent).elements (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame parent))) true
  let ret := levelNumericInputReturn ((markedLevelVertices parent).elements.length-1)
    (selectionSize (markedLevelVertices parent).elements (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame parent) parent.marks))
    (selectionSize (markedLevelVertices parent).elements (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame parent))) true
  let name := markedTowerOriginalAncestorNumericChildName state d ancestor positive loopless allocation value accepted
  let fresh := markedTowerOriginalReturnedNumericFresh parent none singleton returns
  have literal : some fresh=ret := marked_tower_original_ENTIRE_returned_numeric_fresh_literal parent none singleton returns
  have projection := marked_tower_allocated_actual_ENTIRE_returned_numeric_projection_native_and_sources parent allocation none singleton returns loopless joint value
  have child : LevelNumericInputChild name := marked_tower_original_ancestor_ENTIRE_numeric_child_name_is_child state d ancestor positive loopless allocation value accepted fat
  have named : ∃ i,name=levelNumericChildVertex ((markedLevelVertices parent).elements.length-1)
      (selectionSize (markedLevelVertices parent).elements (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame parent) parent.marks))
      (selectionSize (markedLevelVertices parent).elements (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame parent))) true i := by
    generalize same : name=vertex at child ⊢
    cases vertex with
    | mk color coordinate =>
      change color=.inr (some true) at child
      cases child
      exact ⟨coordinate,rfl⟩
  obtain ⟨i,pin⟩ := named
  have native := projection.1.1 i
  have shot : levelActualReturnShot outer.val ret name=(key.1 i).2 := by
    rw [pin]
    exact congrArg (fun pair : Nat × Bool => pair.2) native
  have degree : bipartiteOutDegree numericListing outer.val name=(key.1 i).1.val := by
    rw [pin]
    exact congrArg (fun pair : Nat × Bool => pair.1) native
  have targetCount : levelActualNonReturnDegree numericListing outer.val ret name=
      markedTowerOriginalAncestorNumericChildNonReturnTargets state d ancestor positive loopless allocation value accepted := by
    rw [←literal]
    apply congrArg (selectionSize numericListing.elements)
    funext target
    exact propext (and_congr Iff.rfl (projection.2 name target))
  have shotArc : levelActualReturnShot outer.val ret name=true ↔
      markedTowerOriginalAncestorNumericOuterReturnArc state d ancestor positive loopless allocation value accepted := by
    rw [←literal]
    have direct : levelActualReturnShot outer.val (some fresh) name=true ↔ outer.val name fresh := by
      simp only [levelActualReturnShot,decide_eq_true_eq]
      constructor
      · rintro ⟨r,same,arc⟩
        exact (Option.some.inj same).symm ▸ arc
      · exact fun arc => ⟨fresh,rfl,arc⟩
    exact direct
  have qCount : key.2.val=markedTowerOriginalAncestorNumericReturnSourceOwnerCount state d ancestor positive loopless allocation value accepted := by
    calc
      key.2.val=levelActualReturnInDegree numericListing outer.val ret := projection.1.2.symm
      _ = markedTowerOriginalAncestorNumericReturnSourceOwnerCount state d ancestor positive loopless allocation value accepted := by
        rw [←literal]
        change selectionSize numericListing.elements (fun source => outer.val source fresh)=_
        apply congrArg (selectionSize numericListing.elements)
        funext source
        exact propext (projection.2 source fresh)
  refine ⟨⟨i,pin,?_,?_⟩,qCount⟩
  · exact (Iff.of_eq (congrArg (fun b : Bool => b=true) shot.symm)).trans
      (shotArc.trans (marked_tower_original_ancestor_ENTIRE_numeric_outer_return_arc_histogram_prefix state d ancestor positive loopless allocation value accepted))
  · calc
      (key.1 i).1.val=bipartiteOutDegree numericListing outer.val name := degree.symm
      _ = levelActualNonReturnDegree numericListing outer.val ret name+bitValue (levelActualReturnShot outer.val ret name) :=
        level_actual_out_degree_split numericListing outer.val ret name
      _ = markedTowerOriginalAncestorNumericChildNonReturnTargets state d ancestor positive loopless allocation value accepted+bitValue ((key.1 i).2) := by
        rw [targetCount,shot]

theorem marked_tower_original_ancestor_ENTIRE_numeric_child_histogram_FULL_key_interface
    (fat : MarkedTowerOriginalAncestorNumericChildFat state d ancestor positive) :
    (∀ a : {v // ancestor.region (d+1) v},
      markedTowerOriginalAncestorNumericChildFreshShooter state d ancestor positive loopless allocation value accepted a ↔
        ∃ i,towerPhysicalMinimumExit state ancestor a.val=some i) ∧
    (∀ i : Fin (d+1),selectionSize (subtypeListing (towerAncestorPhysicalChildren state d ancestor)
      (markedTowerOriginalAncestorNumericChildFreshShooter state d ancestor positive loopless allocation value accepted)).elements
      (fun a => towerPhysicalMinimumExit state ancestor a.val.val=some i)=towerAncestorHistogram state d ancestor i) ∧
    selectionSize (towerAncestorPhysicalChildren state d ancestor).elements
      (markedTowerOriginalAncestorNumericChildFreshShooter state d ancestor positive loopless allocation value accepted)=
        ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum+
          towerAncestorHistogram state d ancestor ⟨d,by omega⟩ ∧
    (let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
     let key := markedTowerOriginalAncestorNumericNamedKey state d ancestor positive loopless allocation value accepted
     (∃ i : Fin (selectionSize (markedLevelVertices parent).elements (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame parent))),
       markedTowerOriginalAncestorNumericChildName state d ancestor positive loopless allocation value accepted=
         levelNumericChildVertex ((markedLevelVertices parent).elements.length-1)
           (selectionSize (markedLevelVertices parent).elements (markedTowerPhysicalSingletonSlots (markedTowerOriginalPhysicalLevelFrame parent) parent.marks))
           (selectionSize (markedLevelVertices parent).elements (markedTowerPhysicalChildSlots (markedTowerOriginalPhysicalLevelFrame parent))) true i ∧
       ((key.1 i).2=true ↔ 0<((finListing d).elements.map (fun j => towerAncestorHistogram state d ancestor j.castSucc)).sum) ∧
       (key.1 i).1.val=markedTowerOriginalAncestorNumericChildNonReturnTargets state d ancestor positive loopless allocation value accepted+
         bitValue ((key.1 i).2)) ∧
     key.2.val=markedTowerOriginalAncestorNumericReturnSourceOwnerCount state d ancestor positive loopless allocation value accepted) := by
  refine ⟨?_,marked_tower_original_ancestor_ENTIRE_numeric_child_fresh_shooter_ALL_strata state d ancestor positive loopless allocation value accepted fat,?_,
    marked_tower_original_ancestor_ENTIRE_numeric_FULL_child_key_actual_sources state d ancestor positive loopless allocation value accepted fat⟩
  · intro a
    exact (marked_tower_original_ancestor_ENTIRE_numeric_child_fresh_shooter_actual_population state d ancestor positive loopless allocation value accepted a).trans
      ((⟨fun h => h.2,fun h => ⟨fat,h⟩⟩ : _ ↔ markedTowerOriginalAncestorNumericWholeSource state d ancestor positive allocation value a).trans
        (marked_tower_original_ancestor_ENTIRE_numeric_whole_source_actual_minimum state d ancestor positive loopless allocation value a))
  · exact (marked_tower_original_ancestor_ENTIRE_numeric_child_fresh_shooter_count state d ancestor positive loopless allocation value accepted).trans (ite_eq_left fat)

end AncestorNumericChildShooters
end ReducibleFlow.Formal

/-! Independent finite physical native populations, universal depth coverage and BOTH original graph/code inverses. Native histogram/profile grouping and whole PROGRAM remain open. -/
namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}

def MarkedTowerFiniteEntryOwner (C : Type u) :=
  {owner : C → C // ∀ a,owner (owner a)=owner a}
abbrev MarkedTowerFiniteEntrySlot (owner : MarkedTowerFiniteEntryOwner C) :=
  {a : C // owner.val a=a}
abbrev MarkedTowerFiniteEntryLevel (C : Type u) :=
  Sigma (fun owner : MarkedTowerFiniteEntryOwner C =>
    Sigma (fun root : MarkedTowerFiniteEntrySlot owner =>
      {outer : StrongRootedGraph (MarkedTowerFiniteEntrySlot owner) root //
        Acyclic (deleteVertex outer.val root) ∧ ∀ a,owner.val a=root.val → a=root.val}))

noncomputable def markedTowerFiniteEntryOwnerListing (vertices : FiniteListing C) :
    FiniteListing (MarkedTowerFiniteEntryOwner C) :=
  subtypeListing (generalPiListing vertices (fun _ => vertices)) _
noncomputable def markedTowerFiniteEntryLevelListing (vertices : FiniteListing C) :
    FiniteListing (MarkedTowerFiniteEntryLevel C) :=
  sigmaListing (markedTowerFiniteEntryOwnerListing vertices) (fun owner =>
    sigmaListing (subtypeListing vertices (fun a => owner.val a=a)) (fun root =>
      subtypeListing (strongRootedGraphListing (subtypeListing vertices (fun a => owner.val a=a)) root) _))

noncomputable def markedTowerFiniteEntryLevelFrame (vertices : FiniteListing C)
    (level : MarkedTowerFiniteEntryLevel C) : MarkedTowerPhysicalLevelFrame C where
  quotient := MarkedTowerFiniteEntrySlot level.fst
  vertices := subtypeListing vertices (fun a => level.fst.val a=a)
  root := level.snd.fst
  owner a := ⟨level.fst.val a,level.fst.property a⟩
  entry a := a.val
  entryIn a := Subtype.ext a.property
  outer := level.snd.snd.val
  flat := level.snd.snd.property.1
  singletonRoot a same := level.snd.snd.property.2 a (congrArg Subtype.val same)

noncomputable def markedTowerPhysicalFrameFiniteEntryLevel (frame : MarkedTowerPhysicalLevelFrame C) :
    MarkedTowerFiniteEntryLevel C := by
  let owner : MarkedTowerFiniteEntryOwner C := ⟨fun a => frame.entry (frame.owner a),by intro a; exact congrArg frame.entry (frame.entryIn (frame.owner a))⟩
  let labels := markedTowerPhysicalEntryPointLabels frame
  let normalized := markedTowerPhysicalFrameReindex frame labels
  refine ⟨owner,labels.forward frame.root,normalized.outer,normalized.flat,?_⟩
  intro a same
  have own : frame.owner a=frame.root := by
    have image := congrArg frame.owner same
    change frame.owner (frame.entry (frame.owner a))=frame.owner (frame.entry frame.root) at image
    simpa only [frame.entryIn] using image
  exact frame.singletonRoot a own

noncomputable def markedTowerPhysicalFrameFiniteEntryCoordinates (vertices : FiniteListing C)
    (frame : MarkedTowerPhysicalLevelFrame C) :
    MarkedTowerPhysicalFrameCoordinates (LabelIso.identity C) frame
      (markedTowerFiniteEntryLevelFrame vertices (markedTowerPhysicalFrameFiniteEntryLevel frame)) := by
  refine ⟨markedTowerPhysicalEntryPointLabels frame,rfl,fun _ => rfl,fun _ => rfl⟩

theorem marked_tower_physical_ENTIRE_finite_entry_level_roundtrip
    (vertices : FiniteListing C) (level : MarkedTowerFiniteEntryLevel C) :
    markedTowerPhysicalFrameFiniteEntryLevel (markedTowerFiniteEntryLevelFrame vertices level)=level := by
  cases level with
  | mk owner tail =>
    cases tail with
    | mk root outer =>
      refine Sigma.ext rfl ?_
      apply heq_of_eq
      refine Sigma.ext rfl ?_
      apply heq_of_eq
      apply Subtype.ext
      apply Subtype.ext
      funext a b
      change outer.val.val ⟨owner.val a.val,owner.property a.val⟩ ⟨owner.val b.val,owner.property b.val⟩=outer.val.val a b
      have first : (⟨owner.val a.val,owner.property a.val⟩ : MarkedTowerFiniteEntrySlot owner)=a := Subtype.ext a.property
      have second : (⟨owner.val b.val,owner.property b.val⟩ : MarkedTowerFiniteEntrySlot owner)=b := Subtype.ext b.property
      rw [first,second]

noncomputable def MarkedTowerFinitePhysicalCodes : Nat → {C : Type u} → FiniteListing C → Type u
  | 0,_,_ => PEmpty
  | fuel+1,D,vertices => Sigma (fun level : MarkedTowerFiniteEntryLevel D =>
      let frame := markedTowerFiniteEntryLevelFrame vertices level
      (∀ arc : SelfcoreTowerArc frame.outer.val,
        {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a}) ×
      (∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
        MarkedTowerFinitePhysicalCodes fuel (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))))

noncomputable def markedTowerFinitePhysicalCodesListing : (fuel : Nat) → {C : Type u} →
    (vertices : FiniteListing C) → FiniteListing (MarkedTowerFinitePhysicalCodes fuel vertices)
  | 0,_,_ => ⟨[],List.nodup_nil,fun code => PEmpty.elim code⟩
  | fuel+1,_,vertices => sigmaListing (markedTowerFiniteEntryLevelListing vertices) (fun level =>
      let frame := markedTowerFiniteEntryLevelFrame vertices level
      let arcs := subtypeListing (productListing frame.vertices frame.vertices) (fun p => frame.outer.val p.1 p.2)
      let sourceListing := generalPiListing arcs (fun arc =>
        let cells := subtypeListing vertices (fun a => frame.owner a=arc.val.1)
        subtypeListing (predicateListing cells.elements cells.complete) (fun selected => ∃ a,selected a))
      let children := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
      productListing sourceListing (generalPiListing children (fun q =>
        markedTowerFinitePhysicalCodesListing fuel (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))))))

noncomputable def markedTowerFinitePhysicalCodesDecode : (fuel : Nat) → {C : Type u} →
    (vertices : FiniteListing C) → MarkedTowerFinitePhysicalCodes fuel vertices → MarkedTowerPhysicalTreeCode C
  | 0,_,_,code => PEmpty.elim code
  | fuel+1,_,vertices,code =>
      let frame := markedTowerFiniteEntryLevelFrame vertices code.fst
      .node frame code.snd.1 (fun q fat => markedTowerFinitePhysicalCodesDecode fuel
        (optionListing (subtypeListing vertices (fun a => frame.owner a=q))) (code.snd.2 ⟨q,fat⟩))

noncomputable def MarkedTowerFiniteIndependentNativePopulation (fuel : Nat)
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C) :=
  {code : MarkedTowerFinitePhysicalCodes fuel vertices //
    let physical := markedTowerFinitePhysicalCodesDecode fuel vertices code
    MarkedTowerPhysicalTreeNativeLevels physical marks ret ∧
      MarkedTowerPhysicalTreeBodyAdmissible physical ∧ MarkedTowerPhysicalTreeFaithfulReturns physical ∧
        markedTowerPhysicalTreePins physical header marks ∧ MarkedTowerPhysicalTreeIndependentCoreCells physical marks}

noncomputable def markedTowerFiniteIndependentNativePopulationListing (fuel : Nat)
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C) :
    FiniteListing (MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks ret) :=
  subtypeListing (markedTowerFinitePhysicalCodesListing fuel vertices) _

theorem marked_tower_physical_native_ENTIRE_returned_child_size_decrease
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (ret : Option C)
    (native : LevelMarkedFlatSpec frame.outer.val frame.root
      (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q)) (ret.map frame.owner))
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q))).elements.length <
      2*vertices.elements.length+bitValue (!ret.isSome) := by
  classical
  have proper : q≠frame.root := by
    intro same
    obtain ⟨a,b,ha,hb,ne⟩ := fat
    exact ne ((frame.singletonRoot a (ha.trans same)).trans (frame.singletonRoot b (hb.trans same)).symm)
  have excludes : ∀ a,frame.owner a=q → a≠frame.entry frame.root := by
    intro a member same
    exact proper (member.symm.trans ((congrArg frame.owner same).trans (frame.entryIn frame.root)))
  have first := level_selection_excludes_point_bound vertices (frame.entry frame.root) (fun a => frame.owner a=q) excludes
  have length : (optionListing (subtypeListing vertices (fun a => frame.owner a=q))).elements.length=
      selectionSize vertices.elements (fun a => frame.owner a=q)+1 := by
    rw [option_listing_size,selection_size_listing]
  have positive := finite_listing_positive vertices (frame.entry frame.root)
  rw [length]
  cases ret with
  | none => change _ < 2*vertices.elements.length+1; omega
  | some r =>
    have returned := native.properReturn (frame.owner r) rfl
    have rOut : frame.owner r≠q := by
      intro same
      exact returned.2 ⟨returned.1.symm,Or.inr (same.symm ▸ fat)⟩
    let reduced := subtypeListing vertices (fun a => a≠frame.entry frame.root)
    let fresh : {a : C // a≠frame.entry frame.root} := ⟨r,by
      intro same
      exact returned.1 ((frame.entryIn frame.root).symm.trans (congrArg frame.owner same.symm))⟩
    have contained : ∀ a,frame.owner a=q → a≠frame.entry frame.root := excludes
    have retained := contained_selection_size vertices contained
    change selectionSize reduced.elements (fun a => frame.owner a.val=q)=selectionSize vertices.elements (fun a => frame.owner a=q) at retained
    have second := level_selection_excludes_point_bound reduced fresh (fun a => frame.owner a.val=q) (by
      intro a member same
      exact rOut ((congrArg (fun v : {a : C // a≠frame.entry frame.root} => frame.owner v.val) same).symm.trans member))
    rw [retained] at second
    have reducedLength : reduced.elements.length=vertices.elements.length-1 := by
      exact (selection_size_listing vertices _).trans (level_selection_nonpoint_size vertices (frame.entry frame.root))
    rw [reducedLength] at second
    have reducedPositive := finite_listing_positive reduced fresh
    rw [reducedLength] at reducedPositive
    change _ < 2*vertices.elements.length+0
    omega

noncomputable def MarkedTowerPhysicalTreeDepthAtMost {C : Type u} : MarkedTowerPhysicalTreeCode C → Nat → Prop
  | .node _ _ children => fun fuel => 0<fuel ∧ ∀ q fat,MarkedTowerPhysicalTreeDepthAtMost (children q fat) (fuel-1)

theorem marked_tower_physical_ENTIRE_depth_monotone
    (code : MarkedTowerPhysicalTreeCode C) (first second : Nat) (depth : MarkedTowerPhysicalTreeDepthAtMost code first)
    (bound : first≤second) : MarkedTowerPhysicalTreeDepthAtMost code second := by
  induction code generalizing first second with
  | node frame sources children ih =>
    refine ⟨by have positive := depth.1; omega,?_⟩
    intro q fat
    exact ih q fat _ _ (depth.2 q fat) (by omega)

theorem marked_tower_physical_native_ENTIRE_depth_actual_size_bound
    (code : MarkedTowerPhysicalTreeCode C) (vertices : FiniteListing C) (marks : C → Prop) (ret : Option C)
    (native : MarkedTowerPhysicalTreeNativeLevels code marks ret) :
    MarkedTowerPhysicalTreeDepthAtMost code (2*vertices.elements.length+bitValue (!ret.isSome)) := by
  induction code with
  | node frame sources children ih =>
    have positive := finite_listing_positive vertices (frame.entry frame.root)
    refine ⟨by omega,?_⟩
    intro q fat
    let childVertices := optionListing (subtypeListing vertices (fun a => frame.owner a=q))
    have nested := ih q fat childVertices _ (some none) (native.2 q fat)
    have smaller := marked_tower_physical_native_ENTIRE_returned_child_size_decrease vertices frame marks ret native.1 q fat
    change 2*childVertices.elements.length < 2*vertices.elements.length+bitValue (!ret.isSome) at smaller
    change MarkedTowerPhysicalTreeDepthAtMost (children q fat) (2*childVertices.elements.length+0) at nested
    exact marked_tower_physical_ENTIRE_depth_monotone (children q fat) _ _ nested (by omega)


theorem marked_tower_physical_ENTIRE_depth_relabel
    (code : MarkedTowerPhysicalTreeCode C) {D : Type u} (labels : LabelIso C D)
    (fuel : Nat) (depth : MarkedTowerPhysicalTreeDepthAtMost code fuel) :
    MarkedTowerPhysicalTreeDepthAtMost (markedTowerPhysicalTreeRelabel code labels) fuel := by
  induction code generalizing D fuel with
  | node frame sources children ih =>
    refine ⟨depth.1,?_⟩
    intro q fat
    let oldFat := (marked_tower_physical_frame_relabel_fat_iff labels frame q).mpr fat
    exact ih q oldFat (protectedOptionLabels (markedTowerPhysicalCellRelabel labels frame q)) _ (depth.2 q oldFat)

noncomputable def markedTowerFiniteEntrySources (vertices : FiniteListing C)
    (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a}) :
    let other := markedTowerFiniteEntryLevelFrame vertices (markedTowerPhysicalFrameFiniteEntryLevel frame)
    ∀ arc : SelfcoreTowerArc other.outer.val,
      {selected : SelfcoreTowerCell other.owner arc.val.1 → Prop // ∃ a,selected a} :=
  let labels := markedTowerPhysicalEntryPointLabels frame
  fun arc => ⟨fun a => (sources ((markedTowerPhysicalReindexArcIso frame labels).backward arc)).val
    ((markedTowerPhysicalReindexCellIso frame labels arc.val.1).backward a),by
    obtain ⟨a,member⟩ := (sources ((markedTowerPhysicalReindexArcIso frame labels).backward arc)).property
    exact ⟨(markedTowerPhysicalReindexCellIso frame labels arc.val.1).forward a,member⟩⟩

noncomputable def markedTowerFiniteEntryChildren (vertices : FiniteListing C)
    (frame : MarkedTowerPhysicalLevelFrame C)
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q))) :
    let other := markedTowerFiniteEntryLevelFrame vertices (markedTowerPhysicalFrameFiniteEntryLevel frame)
    ∀ q,MarkedTowerPhysicalCellFat other q → MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell other.owner q)) :=
  let labels := markedTowerPhysicalEntryPointLabels frame
  fun q fat => markedTowerPhysicalTreeRelabel
    (children (labels.backward q) ((marked_tower_physical_reindex_fat_iff frame labels q).mpr fat))
    (protectedOptionLabels (markedTowerPhysicalReindexCellIso frame labels q))

theorem marked_tower_physical_ENTIRE_finite_entry_frame_entry
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (q : (markedTowerFiniteEntryLevelFrame vertices (markedTowerPhysicalFrameFiniteEntryLevel frame)).quotient) :
    (markedTowerFiniteEntryLevelFrame vertices (markedTowerPhysicalFrameFiniteEntryLevel frame)).entry q=
      (markedTowerPhysicalFrameReindex frame (markedTowerPhysicalEntryPointLabels frame)).entry q :=
  q.property.symm

noncomputable def markedTowerFiniteEntryPhysicalNode (vertices : FiniteListing C)
    (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q))) : MarkedTowerPhysicalTreeCode C :=
  .node (markedTowerFiniteEntryLevelFrame vertices (markedTowerPhysicalFrameFiniteEntryLevel frame))
    (markedTowerFiniteEntrySources vertices frame sources) (markedTowerFiniteEntryChildren vertices frame children)

theorem marked_tower_physical_ENTIRE_finite_entry_node_graph
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q))) :
    markedTowerPhysicalTreeRelation (markedTowerFiniteEntryPhysicalNode vertices frame sources children)=
      markedTowerPhysicalTreeRelation (.node frame sources children) := by
  funext a b
  apply propext
  apply Iff.trans _ (marked_tower_physical_node_reindex_ENTIRE_relation frame sources children
    (markedTowerPhysicalEntryPointLabels frame) a b)
  change (_ ∨ (_ ∧ b=_ ∧ _)) ↔ (_ ∨ (_ ∧ b=_ ∧ _))
  rw [marked_tower_physical_ENTIRE_finite_entry_frame_entry]
  exact Iff.rfl

theorem marked_tower_physical_ENTIRE_finite_entry_node_conditions
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (header : C) (marks : C → Prop)
    (body : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children))
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns (.node frame sources children))
    (pins : markedTowerPhysicalTreePins (.node frame sources children) header marks) :
    MarkedTowerPhysicalTreeBodyAdmissible (markedTowerFiniteEntryPhysicalNode vertices frame sources children) ∧
      MarkedTowerPhysicalTreeFaithfulReturns (markedTowerFiniteEntryPhysicalNode vertices frame sources children) ∧
      markedTowerPhysicalTreePins (markedTowerFiniteEntryPhysicalNode vertices frame sources children) header marks := by
  let labels := markedTowerPhysicalEntryPointLabels frame
  let other := markedTowerFiniteEntryLevelFrame vertices (markedTowerPhysicalFrameFiniteEntryLevel frame)
  let shifted := markedTowerPhysicalFrameReindex frame labels
  let selected := markedTowerFiniteEntrySources vertices frame sources
  let nested := markedTowerFiniteEntryChildren vertices frame children
  have entry : ∀ q,other.entry q=shifted.entry q := marked_tower_physical_ENTIRE_finite_entry_frame_entry vertices frame
  have same : markedTowerPhysicalTreeRelation (.node other selected nested)=
      markedTowerPhysicalTreeRelation (markedTowerPhysicalNodeReindex frame sources children labels) := by
    funext a b
    apply propext
    change (_ ∨ (_ ∧ b=other.entry _ ∧ _)) ↔ (_ ∨ (_ ∧ b=shifted.entry _ ∧ _))
    rw [entry]
    exact Iff.rfl
  have shiftedBody := marked_tower_physical_node_reindex_ALL_body_admissibility vertices frame sources children body labels
  have shiftedFaithful := marked_tower_physical_node_reindex_ALL_faithful_returns frame sources children faithful labels
  have shiftedPins := (marked_tower_physical_node_reindex_ENTIRE_pins frame sources children labels header marks).mpr pins
  refine ⟨?_,?_,?_⟩
  · intro q fat
    have point : (⟨other.entry q,other.entryIn q⟩ : SelfcoreTowerCell other.owner q)=⟨shifted.entry q,shifted.entryIn q⟩ := Subtype.ext (entry q)
    change (Strong (fun a b : SelfcoreTowerCell other.owner q => markedTowerPhysicalTreeRelation (nested q fat) (some a) (some b)) ∧
      Loopless (fun a b : SelfcoreTowerCell other.owner q => markedTowerPhysicalTreeRelation (nested q fat) (some a) (some b)) ∧
      T1T2Collapse (fun a b : SelfcoreTowerCell other.owner q => markedTowerPhysicalTreeRelation (nested q fat) (some a) (some b)) ⟨other.entry q,other.entryIn q⟩) ∧ _
    rw [point]
    exact shiftedBody q fat
  · intro q fat
    have point : (⟨other.entry q,other.entryIn q⟩ : SelfcoreTowerCell other.owner q)=⟨shifted.entry q,shifted.entryIn q⟩ := Subtype.ext (entry q)
    change markedTowerPhysicalTreeRelation (nested q fat)=returnRelation
      (markedTowerPhysicalTreeRelation (.node other selected nested)) (fun a => other.owner a=q) ⟨other.entry q,other.entryIn q⟩ ∧ _
    rw [same,point]
    exact shiftedFaithful q fat
  · change markedTowerPhysicalTreePins (.node other selected nested) header marks
    refine ⟨(entry other.root).trans shiftedPins.1,?_⟩
    intro q fat
    have point : (⟨other.entry q,other.entryIn q⟩ : SelfcoreTowerCell other.owner q)=⟨shifted.entry q,shifted.entryIn q⟩ := Subtype.ext (entry q)
    rw [point]
    apply Eq.mp _ (shiftedPins.2 q fat)
    congr 1
    funext v
    cases v <;> rfl


theorem marked_tower_physical_ENTIRE_same_frame_child_graph_replacement
    (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children nested : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (graph : ∀ q fat,markedTowerPhysicalTreeRelation (nested q fat)=markedTowerPhysicalTreeRelation (children q fat)) :
    markedTowerPhysicalTreeRelation (.node frame sources nested)=markedTowerPhysicalTreeRelation (.node frame sources children) := by
  funext a b
  change (_ ∨ _)=(_ ∨ _)
  simp only [graph]

theorem marked_tower_physical_ENTIRE_finite_recursive_representation
    (fuel : Nat) (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C)
    (header : C) (marks : C → Prop)
    (depth : MarkedTowerPhysicalTreeDepthAtMost code fuel)
    (body : MarkedTowerPhysicalTreeBodyAdmissible code)
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns code)
    (pins : markedTowerPhysicalTreePins code header marks) :
    ∃ finite : MarkedTowerFinitePhysicalCodes fuel vertices,
      let physical := markedTowerFinitePhysicalCodesDecode fuel vertices finite
      markedTowerPhysicalTreeRelation physical=markedTowerPhysicalTreeRelation code ∧
        MarkedTowerPhysicalTreeBodyAdmissible physical ∧ MarkedTowerPhysicalTreeFaithfulReturns physical ∧
        markedTowerPhysicalTreePins physical header marks := by
  induction fuel generalizing C with
  | zero =>
    cases code with
    | node frame sources children => exact False.elim (Nat.not_lt_zero _ depth.1)
  | succ fuel ih =>
    cases code with
    | node frame sources children =>
      let level := markedTowerPhysicalFrameFiniteEntryLevel frame
      let other := markedTowerFiniteEntryLevelFrame vertices level
      let selected := markedTowerFiniteEntrySources vertices frame sources
      let nested := markedTowerFiniteEntryChildren vertices frame children
      have conditions := marked_tower_physical_ENTIRE_finite_entry_node_conditions vertices frame sources children header marks body faithful pins
      have nestedDepth : ∀ q fat,MarkedTowerPhysicalTreeDepthAtMost (nested q fat) fuel := by
        intro q fat
        let labels := markedTowerPhysicalEntryPointLabels frame
        let oldFat := (marked_tower_physical_reindex_fat_iff frame labels q).mpr fat
        exact marked_tower_physical_ENTIRE_depth_relabel (children (labels.backward q) oldFat)
          (protectedOptionLabels (markedTowerPhysicalReindexCellIso frame labels q)) fuel (depth.2 _ oldFat)
      have all : ∀ q : {q : other.quotient // MarkedTowerPhysicalCellFat other q},
          ∃ finite : MarkedTowerFinitePhysicalCodes fuel (optionListing (subtypeListing vertices (fun a => other.owner a=q.val))),
            let physical := markedTowerFinitePhysicalCodesDecode fuel (optionListing (subtypeListing vertices (fun a => other.owner a=q.val))) finite
            markedTowerPhysicalTreeRelation physical=markedTowerPhysicalTreeRelation (nested q.val q.property) ∧
              MarkedTowerPhysicalTreeBodyAdmissible physical ∧ MarkedTowerPhysicalTreeFaithfulReturns physical ∧
              markedTowerPhysicalTreePins physical (some ⟨other.entry q.val,other.entryIn q.val⟩)
                (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨other.entry q.val,other.entryIn q.val⟩) := by
        intro q
        apply ih (optionListing (subtypeListing vertices (fun a => other.owner a=q.val))) (nested q.val q.property)
          (some ⟨other.entry q.val,other.entryIn q.val⟩) _ (nestedDepth q.val q.property)
          (conditions.1 q.val q.property).2 (conditions.2.1 q.val q.property).2
        apply Eq.mp _ (conditions.2.2.2 q.val q.property)
        congr 1
        funext v
        cases v <;> rfl
      let choices := fun q => Classical.choose (all q)
      let decoded := fun q fat => markedTowerFinitePhysicalCodesDecode fuel
        (optionListing (subtypeListing vertices (fun a => other.owner a=q))) (choices ⟨q,fat⟩)
      have childGraph : ∀ q fat,markedTowerPhysicalTreeRelation (decoded q fat)=markedTowerPhysicalTreeRelation (nested q fat) :=
        fun q fat => (Classical.choose_spec (all ⟨q,fat⟩)).1
      have same := marked_tower_physical_ENTIRE_same_frame_child_graph_replacement other selected nested decoded childGraph
      refine ⟨⟨level,selected,choices⟩,?_⟩
      change markedTowerPhysicalTreeRelation (.node other selected decoded)=markedTowerPhysicalTreeRelation (.node frame sources children) ∧
        MarkedTowerPhysicalTreeBodyAdmissible (.node other selected decoded) ∧
        MarkedTowerPhysicalTreeFaithfulReturns (.node other selected decoded) ∧
        markedTowerPhysicalTreePins (.node other selected decoded) header marks
      refine ⟨same.trans (marked_tower_physical_ENTIRE_finite_entry_node_graph vertices frame sources children),?_,?_,?_⟩
      · intro q fat
        refine ⟨?_,(Classical.choose_spec (all ⟨q,fat⟩)).2.1⟩
        change (Strong (fun a b : SelfcoreTowerCell other.owner q => markedTowerPhysicalTreeRelation (decoded q fat) (some a) (some b)) ∧
          Loopless (fun a b : SelfcoreTowerCell other.owner q => markedTowerPhysicalTreeRelation (decoded q fat) (some a) (some b)) ∧
          T1T2Collapse (fun a b : SelfcoreTowerCell other.owner q => markedTowerPhysicalTreeRelation (decoded q fat) (some a) (some b)) ⟨other.entry q,other.entryIn q⟩)
        rw [childGraph]
        exact (conditions.1 q fat).1
      · intro q fat
        refine ⟨?_,(Classical.choose_spec (all ⟨q,fat⟩)).2.2.1⟩
        change markedTowerPhysicalTreeRelation (decoded q fat)=returnRelation
          (markedTowerPhysicalTreeRelation (.node other selected decoded)) (fun a => other.owner a=q) ⟨other.entry q,other.entryIn q⟩
        rw [childGraph,same]
        exact (conditions.2.1 q fat).1
      · refine ⟨conditions.2.2.1,?_⟩
        intro q fat
        apply Eq.mp _ (Classical.choose_spec (all ⟨q,fat⟩)).2.2.2
        congr 1
        funext v
        cases v <;> rfl


theorem marked_ENTIRE_original_joint_core_finite_independent_native_coverage
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    ∃ finite : MarkedTowerFiniteIndependentNativePopulation (2*state.vertices.elements.length+1)
        state.vertices state.header state.marks none,
      markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode _ state.vertices finite.val)=state.relation := by
  let original := markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted
  have spec := marked_ENTIRE_original_joint_core_NORMALIZED_graph_pins_returns_body_and_core state loopless accepted
  have native := marked_ENTIRE_original_joint_core_NORMALIZED_actual_native_levels state loopless accepted
  have depth := marked_tower_physical_native_ENTIRE_depth_actual_size_bound original state.vertices state.marks none native
  obtain ⟨finite,graph,body,faithful,pins⟩ := marked_tower_physical_ENTIRE_finite_recursive_representation
    (2*state.vertices.elements.length+1) state.vertices original state.header state.marks depth spec.2.2.2.1 spec.2.2.1 spec.2.1
  let physical := markedTowerFinitePhysicalCodesDecode (2*state.vertices.elements.length+1) state.vertices finite
  have same : markedTowerPhysicalTreeRelation physical=state.relation := graph.trans spec.1
  have joint : TowerPhysicalJointCore (markedTowerPhysicalTreeRelation physical) state.header state.marks := by
    rw [same]
    exact accepted
  have conditions := (marked_tower_physical_ENTIRE_joint_core_iff_local_conditions state.vertices physical state.header state.marks body faithful pins).mp joint
  have actual := (marked_tower_physical_ENTIRE_local_grammar_iff_actual_native_levels state.vertices physical state.header state.marks body faithful pins conditions.2).mp conditions.1
  exact ⟨⟨finite,actual,body,faithful,pins,conditions.2⟩,same⟩

theorem marked_tower_finite_independent_native_population_ENTIRE_original_core
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (finite : MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks none) :
    TowerPhysicalJointCore (markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel vertices finite.val)) header marks := by
  let physical := markedTowerFinitePhysicalCodesDecode fuel vertices finite.val
  have spec := finite.property
  have levels := marked_tower_physical_ENTIRE_native_levels_imply_local_validity physical marks none spec.1
  exact (marked_tower_physical_ENTIRE_joint_core_iff_local_conditions vertices physical header marks spec.2.1 spec.2.2.1 spec.2.2.2.1).mpr ⟨levels,spec.2.2.2.2⟩


theorem marked_tower_finite_entry_level_ENTIRE_physical_unique
    (vertices : FiniteListing C) (first second : MarkedTowerFiniteEntryLevel C)
    (sources : ∀ arc : SelfcoreTowerArc (markedTowerFiniteEntryLevelFrame vertices first).outer.val,
      {selected : SelfcoreTowerCell (markedTowerFiniteEntryLevelFrame vertices first).owner arc.val.1 → Prop // ∃ a,selected a})
    (selected : ∀ arc : SelfcoreTowerArc (markedTowerFiniteEntryLevelFrame vertices second).outer.val,
      {selected : SelfcoreTowerCell (markedTowerFiniteEntryLevelFrame vertices second).owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat (markedTowerFiniteEntryLevelFrame vertices first) q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell (markedTowerFiniteEntryLevelFrame vertices first).owner q)))
    (nested : ∀ q,MarkedTowerPhysicalCellFat (markedTowerFiniteEntryLevelFrame vertices second) q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell (markedTowerFiniteEntryLevelFrame vertices second).owner q)))
    (owners : ∀ a,first.fst.val a=second.fst.val a)
    (roots : first.snd.fst.val=second.snd.fst.val)
    (shots : ∀ a b,(markedTowerPhysicalTreeLevelData (.node (markedTowerFiniteEntryLevelFrame vertices first) sources children)).shots a b ↔
      (markedTowerPhysicalTreeLevelData (.node (markedTowerFiniteEntryLevelFrame vertices second) selected nested)).shots a b) : first=second := by
  cases first with
  | mk owner tail =>
    cases second with
    | mk other rest =>
      have same : owner=other := Subtype.ext (funext owners)
      cases same
      cases tail with
      | mk root outer =>
        cases rest with
        | mk target graph =>
          have sameRoot : root=target := Subtype.ext roots
          cases sameRoot
          refine Sigma.ext rfl ?_
          apply heq_of_eq
          refine Sigma.ext rfl ?_
          apply heq_of_eq
          apply Subtype.ext
          apply Subtype.ext
          funext q r
          apply propext
          let firstFrame := markedTowerFiniteEntryLevelFrame vertices ⟨owner,root,outer⟩
          let secondFrame := markedTowerFiniteEntryLevelFrame vertices ⟨owner,root,graph⟩
          let coords : MarkedTowerPhysicalFrameCoordinates (LabelIso.identity C) firstFrame secondFrame :=
            ⟨LabelIso.identity _,rfl,fun _ => rfl,fun _ => rfl⟩
          exact marked_tower_physical_matched_ALL_outer_arcs firstFrame sources children secondFrame selected nested coords shots q r

theorem marked_tower_finite_recursive_native_ENTIRE_graph_injective
    (fuel : Nat) (vertices : FiniteListing C)
    (first second : MarkedTowerFinitePhysicalCodes fuel vertices) (header : C) (marks : C → Prop)
    (body : MarkedTowerPhysicalTreeBodyAdmissible (markedTowerFinitePhysicalCodesDecode fuel vertices first))
    (otherBody : MarkedTowerPhysicalTreeBodyAdmissible (markedTowerFinitePhysicalCodesDecode fuel vertices second))
    (faithful : MarkedTowerPhysicalTreeFaithfulReturns (markedTowerFinitePhysicalCodesDecode fuel vertices first))
    (otherFaithful : MarkedTowerPhysicalTreeFaithfulReturns (markedTowerFinitePhysicalCodesDecode fuel vertices second))
    (pins : markedTowerPhysicalTreePins (markedTowerFinitePhysicalCodesDecode fuel vertices first) header marks)
    (otherPins : markedTowerPhysicalTreePins (markedTowerFinitePhysicalCodesDecode fuel vertices second) header marks)
    (graph : markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel vertices first)=
      markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel vertices second)) : first=second := by
  induction fuel generalizing C with
  | zero => exact PEmpty.elim first
  | succ fuel ih =>
    cases first with
    | mk level contents =>
      cases second with
      | mk other choices =>
        let frame := markedTowerFiniteEntryLevelFrame vertices level
        let target := markedTowerFiniteEntryLevelFrame vertices other
        let children := fun q fat => markedTowerFinitePhysicalCodesDecode fuel
          (optionListing (subtypeListing vertices (fun a => frame.owner a=q))) (contents.2 ⟨q,fat⟩)
        let nested := fun q fat => markedTowerFinitePhysicalCodesDecode fuel
          (optionListing (subtypeListing vertices (fun a => target.owner a=q))) (choices.2 ⟨q,fat⟩)
        have recovered := marked_tower_physical_tree_level_data_ENTIRE_unique vertices vertices
          (.node frame contents.1 children) (.node target choices.1 nested) (LabelIso.identity C) body otherBody
          (pins.1.trans otherPins.1.symm) (fun a b => Iff.of_eq (congrFun (congrFun graph a) b))
        have sameLevel : level=other := marked_tower_finite_entry_level_ENTIRE_physical_unique vertices level other contents.1 choices.1 children nested
          recovered.1 (pins.1.trans otherPins.1.symm) recovered.2.2
        cases sameLevel
        have sourceSame : contents.1=choices.1 := by
          funext arc
          apply Subtype.ext
          funext a
          apply propext
          exact (marked_tower_physical_tree_ALL_literal_source_subsets frame contents.1 children arc a).symm.trans
            ((recovered.2.2 a.val (frame.entry arc.val.2)).trans
              (marked_tower_physical_tree_ALL_literal_source_subsets frame choices.1 nested arc a))
        have childSame : contents.2=choices.2 := by
          funext q
          have childGraph : markedTowerPhysicalTreeRelation (children q.val q.property)=markedTowerPhysicalTreeRelation (nested q.val q.property) := by
            exact (faithful q.val q.property).1.trans ((congrArg (fun E => returnRelation E
              (fun a => frame.owner a=q.val) ⟨frame.entry q.val,frame.entryIn q.val⟩) graph).trans (otherFaithful q.val q.property).1.symm)
          exact ih (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))) (contents.2 q) (choices.2 q)
            (some ⟨frame.entry q.val,frame.entryIn q.val⟩) _ (body q.val q.property).2 (otherBody q.val q.property).2
            (faithful q.val q.property).2 (otherFaithful q.val q.property).2
            (pins.2 q.val q.property) (otherPins.2 q.val q.property) childGraph
        have same : contents=choices := Prod.ext sourceSame childSame
        exact congrArg (fun data => Sigma.mk level data) same


abbrev MarkedTowerFiniteOriginalJointCoreGraphs (C : Type u) (header : C) (marks : C → Prop) :=
  {graph : StrongRootedGraph C header // TowerPhysicalJointCore graph.val header marks}

noncomputable def markedTowerFiniteOriginalJointCoreGraphListing (vertices : FiniteListing C)
    (header : C) (marks : C → Prop) : FiniteListing (MarkedTowerFiniteOriginalJointCoreGraphs C header marks) :=
  subtypeListing (strongRootedGraphListing vertices header) _

noncomputable def markedTowerFiniteIndependentNativeToOriginal (fuel : Nat)
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (finite : MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks none) :
    MarkedTowerFiniteOriginalJointCoreGraphs C header marks := by
  let code := markedTowerFinitePhysicalCodesDecode fuel vertices finite.val
  have body := finite.property.2.1
  have pins := finite.property.2.2.2.1
  have joint := marked_tower_finite_independent_native_population_ENTIRE_original_core fuel vertices header marks finite
  refine ⟨⟨markedTowerPhysicalTreeRelation code,?_⟩,joint⟩
  change MarkedTowerPhysicalTreeBodyAdmissible code at body
  change markedTowerPhysicalTreePins code header marks at pins
  generalize same : code=physical at body pins ⊢
  cases physical with
  | node frame sources children =>
    let data := markedTowerPhysicalTreeInflationData vertices frame sources children body
    let state := selfcoreIndependentInflationState vertices frame.entryIn frame.root frame.outer data marks
    have graph : state.relation=markedTowerPhysicalTreeRelation (.node frame sources children) :=
      marked_tower_physical_tree_ENTIRE_independent_inflation vertices frame sources children body
    rw [← graph]
    exact ⟨state.strong,single_entry_inflation_loopless data,pins.1 ▸ state.headerValid⟩

theorem marked_tower_finite_independent_native_to_original_ENTIRE_graph
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (finite : MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks none) :
    (markedTowerFiniteIndependentNativeToOriginal fuel vertices header marks finite).val.val=
      markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel vertices finite.val) := by
  rfl

theorem marked_tower_finite_original_ENTIRE_independent_native_exists
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (graph : MarkedTowerFiniteOriginalJointCoreGraphs C header marks) :
    ∃ finite : MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices header marks none,
      markedTowerFiniteIndependentNativeToOriginal _ vertices header marks finite=graph := by
  let state : MarkedStrongState := ⟨C,vertices,graph.val.val,header,marks,graph.val.property.1,graph.val.property.2.2⟩
  obtain ⟨finite,same⟩ := marked_ENTIRE_original_joint_core_finite_independent_native_coverage state graph.val.property.2.1 graph.property
  refine ⟨finite,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact (marked_tower_finite_independent_native_to_original_ENTIRE_graph _ vertices header marks finite).trans same

noncomputable def markedTowerFiniteOriginalToIndependentNative
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (graph : MarkedTowerFiniteOriginalJointCoreGraphs C header marks) :
    MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices header marks none :=
  Classical.choose (marked_tower_finite_original_ENTIRE_independent_native_exists vertices header marks graph)

theorem marked_tower_finite_original_ENTIRE_independent_native_graph_inverse
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (graph : MarkedTowerFiniteOriginalJointCoreGraphs C header marks) :
    markedTowerFiniteIndependentNativeToOriginal _ vertices header marks
      (markedTowerFiniteOriginalToIndependentNative vertices header marks graph)=graph :=
  Classical.choose_spec (marked_tower_finite_original_ENTIRE_independent_native_exists vertices header marks graph)

theorem marked_tower_finite_independent_native_ENTIRE_original_code_inverse
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (finite : MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices header marks none) :
    markedTowerFiniteOriginalToIndependentNative vertices header marks
      (markedTowerFiniteIndependentNativeToOriginal _ vertices header marks finite)=finite := by
  let recovered := markedTowerFiniteOriginalToIndependentNative vertices header marks
    (markedTowerFiniteIndependentNativeToOriginal _ vertices header marks finite)
  have inverse := marked_tower_finite_original_ENTIRE_independent_native_graph_inverse vertices header marks
    (markedTowerFiniteIndependentNativeToOriginal _ vertices header marks finite)
  have same := congrArg (fun graph : MarkedTowerFiniteOriginalJointCoreGraphs C header marks => graph.val.val) inverse
  rw [marked_tower_finite_independent_native_to_original_ENTIRE_graph,
    marked_tower_finite_independent_native_to_original_ENTIRE_graph] at same
  apply Subtype.ext
  exact marked_tower_finite_recursive_native_ENTIRE_graph_injective _ vertices recovered.val finite.val header marks
    recovered.property.2.1 finite.property.2.1 recovered.property.2.2.1 finite.property.2.2.1
    recovered.property.2.2.2.1 finite.property.2.2.2.1 same

noncomputable def markedTowerFiniteIndependentNativeOriginalLabels
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    LabelIso (MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices header marks none)
      (MarkedTowerFiniteOriginalJointCoreGraphs C header marks) where
  forward := markedTowerFiniteIndependentNativeToOriginal _ vertices header marks
  backward := markedTowerFiniteOriginalToIndependentNative vertices header marks
  left_inverse := marked_tower_finite_independent_native_ENTIRE_original_code_inverse vertices header marks
  right_inverse := marked_tower_finite_original_ENTIRE_independent_native_graph_inverse vertices header marks

theorem marked_tower_ENTIRE_original_joint_core_independent_finite_native_population_count
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length=
      (markedTowerFiniteIndependentNativePopulationListing (2*vertices.elements.length+1) vertices header marks none).elements.length := by
  let labels := markedTowerFiniteIndependentNativeOriginalLabels vertices header marks
  exact (bijection_listing_length
    (markedTowerFiniteIndependentNativePopulationListing (2*vertices.elements.length+1) vertices header marks none)
    (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
    labels.forward labels.backward labels.left_inverse labels.right_inverse).symm

end ReducibleFlow.Formal


/-! Independent finite native FULL-key census, exact complete child-naming division, and BOTH recursively accepted node maps. The scalar lift/multinomial/evaluator joins remain open. -/

namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}

/-! A shape chooses physical owners and entries, before choosing any outer
graph. The star is only a witness frame; its graph is replaced by the independently
chosen native outer graph in every decoded object. -/
abbrev MarkedTowerFiniteEntryShape (C : Type u) :=
  Sigma (fun owner : MarkedTowerFiniteEntryOwner C =>
    {root : MarkedTowerFiniteEntrySlot owner // ∀ a,owner.val a=root.val → a=root.val})

noncomputable def markedTowerFiniteEntryShapeListing (vertices : FiniteListing C) :
    FiniteListing (MarkedTowerFiniteEntryShape C) :=
  sigmaListing (markedTowerFiniteEntryOwnerListing vertices) (fun owner =>
    subtypeListing (subtypeListing vertices (fun a => owner.val a=a)) _)

noncomputable def markedTowerFiniteEntryShapeLevel (vertices : FiniteListing C)
    (shape : MarkedTowerFiniteEntryShape C) : MarkedTowerFiniteEntryLevel C :=
  let graph := starFlatGraph (subtypeListing vertices (fun a => shape.fst.val a=a)) shape.snd.val
  ⟨shape.fst,shape.snd.val,flatToStrongRootedGraph graph,graph.property.2.1,shape.snd.property⟩

noncomputable def markedTowerFiniteEntryShapeFrame (vertices : FiniteListing C)
    (shape : MarkedTowerFiniteEntryShape C) : MarkedTowerPhysicalLevelFrame C :=
  markedTowerFiniteEntryLevelFrame vertices (markedTowerFiniteEntryShapeLevel vertices shape)

def markedTowerFiniteEntryLevelShape (level : MarkedTowerFiniteEntryLevel C) :
    MarkedTowerFiniteEntryShape C :=
  ⟨level.fst,level.snd.fst,level.snd.snd.property.2⟩

abbrev MarkedTowerFiniteNativeShape (vertices : FiniteListing C)
    (header : C) (marks : C → Prop) (ret : Option C) :=
  {shape : MarkedTowerFiniteEntryShape C //
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    frame.entry frame.root=header ∧
      LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
        (markedTowerPhysicalChildSlots frame) (ret.map frame.owner)}

noncomputable def markedTowerFiniteNativeShapeListing (vertices : FiniteListing C)
    (header : C) (marks : C → Prop) (ret : Option C) :
    FiniteListing (MarkedTowerFiniteNativeShape vertices header marks ret) :=
  subtypeListing (markedTowerFiniteEntryShapeListing vertices) _

section FiniteCompleteNativeContents
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (ret : Option C)
variable (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
  (markedTowerPhysicalChildSlots frame) (ret.map frame.owner))
variable (indexing : LabelIso (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
  {q : frame.quotient // markedTowerPhysicalChildSlots frame q})

abbrev MarkedTowerFiniteNativePhysicalChildren :=
  ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
    MarkedTowerFinitePhysicalCodes fuel (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))

abbrev MarkedTowerFiniteNativeNumericChildren :=
  ∀ i : Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)),
    MarkedTowerFinitePhysicalCodes fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=(indexing.forward i).val)))

noncomputable def markedTowerFiniteNativePhysicalChildrenListing :
    FiniteListing (MarkedTowerFiniteNativePhysicalChildren fuel vertices frame) :=
  generalPiListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)) (fun q =>
    markedTowerFinitePhysicalCodesListing fuel (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))))

noncomputable def markedTowerFiniteNativeNumericChildrenListing :
    FiniteListing (MarkedTowerFiniteNativeNumericChildren fuel vertices frame indexing) :=
  generalPiListing (finListing _) (fun i =>
    markedTowerFinitePhysicalCodesListing fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=(indexing.forward i).val))))

noncomputable def markedTowerFiniteNativeNumericChildLabels :
    LabelIso (MarkedTowerFiniteNativePhysicalChildren fuel vertices frame)
      (MarkedTowerFiniteNativeNumericChildren fuel vertices frame indexing) :=
  dependentPiReindexLabels (markedTowerPhysicalNativeFatChildIndexLabels frame indexing)
    (fun q => MarkedTowerFinitePhysicalCodes fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))))

abbrev MarkedTowerFiniteNativePhysicalContents :=
  Sigma (fun outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) =>
    MarkedTowerPhysicalNativeSources frame marks (ret.map frame.owner) outer ×
      MarkedTowerFiniteNativePhysicalChildren fuel vertices frame)

abbrev MarkedTowerFiniteNativeNumericContents :=
  Sigma (fun outer : MarkedTowerNumericNativeOuter frame marks (ret.map frame.owner) =>
    MarkedTowerNumericNativeSources frame marks (ret.map frame.owner) colors indexing outer ×
      MarkedTowerFiniteNativeNumericChildren fuel vertices frame indexing)

noncomputable def markedTowerFiniteNativePhysicalContentsListing :
    FiniteListing (MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks ret) :=
  sigmaListing (levelMarkedFlatGraphListing frame.vertices frame.root
    (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q)
    (ret.map frame.owner)) (fun outer =>
      productListing (generalPiListing
        (subtypeListing (productListing frame.vertices frame.vertices) (fun p => outer.val p.1 p.2))
        (fun arc =>
          let cells := subtypeListing vertices (fun a => frame.owner a=arc.val.1)
          subtypeListing (predicateListing cells.elements cells.complete) (fun selected => ∃ a,selected a)))
        (markedTowerFiniteNativePhysicalChildrenListing fuel vertices frame))

noncomputable def markedTowerFiniteNativePhysicalNumericContentsLabels :
    LabelIso (MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks ret)
      (MarkedTowerFiniteNativeNumericContents fuel vertices frame marks ret colors indexing) :=
  (sigmaFiberwiseLabels _ _ (fun outer => productTransportLabels
    (markedTowerPhysicalNativeNumericSourceLabels frame marks (ret.map frame.owner) colors indexing outer)
    (markedTowerFiniteNativeNumericChildLabels fuel vertices frame indexing))).trans
    (dependentSigmaReindexLabels (markedTowerPhysicalNativeNumericOuterLabels frame marks (ret.map frame.owner) colors indexing)
      (fun outer => MarkedTowerNumericNativeSources frame marks (ret.map frame.owner) colors indexing outer ×
        MarkedTowerFiniteNativeNumericChildren fuel vertices frame indexing))

noncomputable def markedTowerFiniteNativeNumericContentsListing :
    FiniteListing (MarkedTowerFiniteNativeNumericContents fuel vertices frame marks ret colors indexing) :=
  let labels := markedTowerFiniteNativePhysicalNumericContentsLabels fuel vertices frame marks ret colors indexing
  let source := markedTowerFiniteNativePhysicalContentsListing fuel vertices frame marks ret
  listingFromCover (source.elements.map labels.forward) (fun contents =>
    List.mem_map.mpr ⟨labels.backward contents,source.complete _,labels.right_inverse contents⟩)

noncomputable def markedTowerFiniteNativePhysicalContentsDecode
    (contents : MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks ret) :
    MarkedTowerPhysicalTreeCode C :=
  markedTowerPhysicalNativeContentsCode frame marks (ret.map frame.owner)
    ⟨contents.fst,contents.snd.1,fun q => markedTowerFinitePhysicalCodesDecode fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))) (contents.snd.2 q)⟩

noncomputable def MarkedTowerFiniteNativePhysicalContentsAccepted
    (contents : MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks ret) : Prop :=
  let code := markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret contents
  MarkedTowerPhysicalTreeNativeLevels code marks ret ∧
    MarkedTowerPhysicalTreeBodyAdmissible code ∧ MarkedTowerPhysicalTreeFaithfulReturns code ∧
      markedTowerPhysicalTreePins code header marks ∧ MarkedTowerPhysicalTreeIndependentCoreCells code marks

noncomputable def MarkedTowerFiniteNativeNumericContentsAccepted
    (contents : MarkedTowerFiniteNativeNumericContents fuel vertices frame marks ret colors indexing) : Prop :=
  MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices frame header marks ret
    ((markedTowerFiniteNativePhysicalNumericContentsLabels fuel vertices frame marks ret colors indexing).backward contents)

noncomputable def markedTowerFiniteNativeAcceptedPhysicalContentsListing :
    FiniteListing {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks ret //
      MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices frame header marks ret contents} :=
  subtypeListing (markedTowerFiniteNativePhysicalContentsListing fuel vertices frame marks ret) _

noncomputable def markedTowerFiniteNativeAcceptedNumericContentsListing :
    FiniteListing {contents : MarkedTowerFiniteNativeNumericContents fuel vertices frame marks ret colors indexing //
      MarkedTowerFiniteNativeNumericContentsAccepted fuel vertices frame header marks ret colors indexing contents} :=
  subtypeListing (markedTowerFiniteNativeNumericContentsListing fuel vertices frame marks ret colors indexing) _

noncomputable def markedTowerFiniteNativeAcceptedPhysicalNumericContentsLabels :
    LabelIso
      {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks ret //
        MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices frame header marks ret contents}
      {contents : MarkedTowerFiniteNativeNumericContents fuel vertices frame marks ret colors indexing //
        MarkedTowerFiniteNativeNumericContentsAccepted fuel vertices frame header marks ret colors indexing contents} :=
  markedSubtypeLabels (markedTowerFiniteNativePhysicalNumericContentsLabels fuel vertices frame marks ret colors indexing) _ _
    (fun contents => by
      unfold MarkedTowerFiniteNativeNumericContentsAccepted
      rw [LabelIso.left_inverse])

end FiniteCompleteNativeContents

noncomputable def markedTowerFiniteNativeContentsLevel
    (vertices : FiniteListing C) (shape : MarkedTowerFiniteEntryShape C) (marks : C → Prop) (ret : Option C)
    (outer : MarkedTowerPhysicalNativeOuter (markedTowerFiniteEntryShapeFrame vertices shape) marks
      (ret.map (markedTowerFiniteEntryShapeFrame vertices shape).owner)) : MarkedTowerFiniteEntryLevel C :=
  let frame := markedTowerFiniteEntryShapeFrame vertices shape
  ⟨shape.fst,shape.snd.val,
    ⟨outer.val,outer.property.strong,outer.property.loopless,
      flat_root_reducible frame.vertices.elements frame.vertices.complete (outer.property.strong frame.root) outer.property.flat⟩,
    outer.property.flat,shape.snd.property⟩

noncomputable def markedTowerFiniteNativeContentsCode
    (fuel : Nat) (vertices : FiniteListing C) (shape : MarkedTowerFiniteEntryShape C) (marks : C → Prop) (ret : Option C)
    (contents : MarkedTowerFiniteNativePhysicalContents fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape) marks ret) :
    MarkedTowerFinitePhysicalCodes (fuel+1) vertices :=
  ⟨markedTowerFiniteNativeContentsLevel vertices shape marks ret contents.fst,contents.snd⟩

theorem marked_tower_finite_native_contents_ENTIRE_decode
    (fuel : Nat) (vertices : FiniteListing C) (shape : MarkedTowerFiniteEntryShape C) (marks : C → Prop) (ret : Option C)
    (contents : MarkedTowerFiniteNativePhysicalContents fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape) marks ret) :
    markedTowerFinitePhysicalCodesDecode (fuel+1) vertices
      (markedTowerFiniteNativeContentsCode fuel vertices shape marks ret contents)=
      markedTowerFiniteNativePhysicalContentsDecode fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape) marks ret contents := by
  rfl

abbrev MarkedTowerFiniteNativeNodeContents (fuel : Nat) (vertices : FiniteListing C)
    (header : C) (marks : C → Prop) (ret : Option C) :=
  Sigma (fun shape : MarkedTowerFiniteNativeShape vertices header marks ret =>
    {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val) marks ret //
      MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices
        (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks ret contents})

noncomputable def markedTowerFiniteNativeNodeContentsListing (fuel : Nat) (vertices : FiniteListing C)
    (header : C) (marks : C → Prop) (ret : Option C) :
    FiniteListing (MarkedTowerFiniteNativeNodeContents fuel vertices header marks ret) :=
  sigmaListing (markedTowerFiniteNativeShapeListing vertices header marks ret) (fun shape =>
    markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks ret)

noncomputable def markedTowerFiniteNativeNodeContentsToPopulation
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C)
    (node : MarkedTowerFiniteNativeNodeContents fuel vertices header marks ret) :
    MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices header marks ret :=
  ⟨markedTowerFiniteNativeContentsCode fuel vertices node.fst.val marks ret node.snd.val,
    (marked_tower_finite_native_contents_ENTIRE_decode fuel vertices node.fst.val marks ret node.snd.val).symm ▸ node.snd.property⟩

noncomputable def markedTowerFiniteNativePopulationToNodeContents
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C)
    (population : MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices header marks ret) :
    MarkedTowerFiniteNativeNodeContents fuel vertices header marks ret := by
  rcases population with ⟨⟨level,sources,children⟩,spec⟩
  let frame := markedTowerFiniteEntryLevelFrame vertices level
  let shape := markedTowerFiniteEntryLevelShape level
  let base := markedTowerFiniteEntryShapeFrame vertices shape
  have colors : LevelSlotColorSpec base.root (markedTowerPhysicalSingletonSlots base marks)
      (markedTowerPhysicalChildSlots base) (ret.map base.owner) :=
    marked_tower_physical_actual_native_slot_color_spec frame marks (ret.map frame.owner) spec.1.1
  let nativeShape : MarkedTowerFiniteNativeShape vertices header marks ret := ⟨shape,spec.2.2.2.1.1,colors⟩
  let outer : MarkedTowerPhysicalNativeOuter base marks (ret.map base.owner) := ⟨level.snd.snd.val.val,by
    have seeds : (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q)=
        (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q)) :=
      funext (fun q => propext (marked_tower_physical_ALL_native_slot_union frame marks q))
    change LevelMarkedFlatSpec frame.outer.val frame.root
      (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q) (ret.map frame.owner)
    rw [seeds]
    exact spec.1.1⟩
  let contents : MarkedTowerFiniteNativePhysicalContents fuel vertices base marks ret := ⟨outer,sources,children⟩
  refine ⟨nativeShape,contents,?_⟩
  have same : markedTowerFiniteNativePhysicalContentsDecode fuel vertices base marks ret contents=
      markedTowerFinitePhysicalCodesDecode (fuel+1) vertices ⟨level,sources,children⟩ := by rfl
  change MarkedTowerPhysicalTreeNativeLevels (markedTowerFiniteNativePhysicalContentsDecode fuel vertices base marks ret contents) marks ret ∧
    MarkedTowerPhysicalTreeBodyAdmissible (markedTowerFiniteNativePhysicalContentsDecode fuel vertices base marks ret contents) ∧
    MarkedTowerPhysicalTreeFaithfulReturns (markedTowerFiniteNativePhysicalContentsDecode fuel vertices base marks ret contents) ∧
    markedTowerPhysicalTreePins (markedTowerFiniteNativePhysicalContentsDecode fuel vertices base marks ret contents) header marks ∧
    MarkedTowerPhysicalTreeIndependentCoreCells (markedTowerFiniteNativePhysicalContentsDecode fuel vertices base marks ret contents) marks
  rw [same]
  exact spec

theorem marked_tower_finite_native_ENTIRE_population_node_inverse
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C)
    (population : MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices header marks ret) :
    markedTowerFiniteNativeNodeContentsToPopulation fuel vertices header marks ret
      (markedTowerFiniteNativePopulationToNodeContents fuel vertices header marks ret population)=population := by
  rcases population with ⟨⟨⟨owner,root,outer⟩,sources,children⟩,spec⟩
  rfl

theorem marked_tower_finite_native_ENTIRE_node_population_inverse
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C)
    (node : MarkedTowerFiniteNativeNodeContents fuel vertices header marks ret) :
    markedTowerFiniteNativePopulationToNodeContents fuel vertices header marks ret
      (markedTowerFiniteNativeNodeContentsToPopulation fuel vertices header marks ret node)=node := by
  rcases node with ⟨⟨⟨owner,⟨root,singleton⟩⟩,proper⟩,⟨⟨outer,sources,children⟩,spec⟩⟩
  rfl

noncomputable def markedTowerFiniteNativePopulationNodeLabels
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C) :
    LabelIso (MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices header marks ret)
      (MarkedTowerFiniteNativeNodeContents fuel vertices header marks ret) where
  forward := markedTowerFiniteNativePopulationToNodeContents fuel vertices header marks ret
  backward := markedTowerFiniteNativeNodeContentsToPopulation fuel vertices header marks ret
  left_inverse := marked_tower_finite_native_ENTIRE_population_node_inverse fuel vertices header marks ret
  right_inverse := marked_tower_finite_native_ENTIRE_node_population_inverse fuel vertices header marks ret

theorem marked_tower_finite_native_ENTIRE_independent_shape_census
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C) :
    finiteCardinality ⟨markedTowerFiniteIndependentNativePopulationListing (fuel+1) vertices header marks ret⟩=
      ((markedTowerFiniteNativeShapeListing vertices header marks ret).elements.map (fun shape =>
        finiteCardinality ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices
          (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks ret⟩)).sum := by
  let labels := markedTowerFiniteNativePopulationNodeLabels fuel vertices header marks ret
  rw [cardinality_bijection _ ⟨markedTowerFiniteNativeNodeContentsListing fuel vertices header marks ret⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse]
  exact cardinality_sigma (markedTowerFiniteNativeShapeListing vertices header marks ret) (fun shape =>
    ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks ret⟩) _

section CompleteFiniteChildNaming
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)

abbrev MarkedTowerFiniteNativeChildIndexing :=
  LabelIso (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
    {q : frame.quotient // markedTowerPhysicalChildSlots frame q}

noncomputable def markedTowerFiniteNativeChildIndexingPermutationLabels :
    LabelIso (MarkedTowerFiniteNativeChildIndexing frame)
      (LabelIso {q : frame.quotient // markedTowerPhysicalChildSlots frame q}
        {q : frame.quotient // markedTowerPhysicalChildSlots frame q}) where
  forward indexing := (markedTowerPhysicalActualNativeChildIndexing frame).symm.trans indexing
  backward permutation := (markedTowerPhysicalActualNativeChildIndexing frame).trans permutation
  left_inverse := by
    intro indexing
    apply label_iso_ext
    intro i
    exact congrArg indexing.forward ((markedTowerPhysicalActualNativeChildIndexing frame).left_inverse i)
  right_inverse := by
    intro permutation
    apply label_iso_ext
    intro q
    exact congrArg permutation.forward ((markedTowerPhysicalActualNativeChildIndexing frame).right_inverse q)

noncomputable def markedTowerFiniteNativeChildIndexingListing :
    FiniteListing (MarkedTowerFiniteNativeChildIndexing frame) :=
  let labels := markedTowerFiniteNativeChildIndexingPermutationLabels frame
  let source := labelIsoListing (subtypeListing frame.vertices (markedTowerPhysicalChildSlots frame))
  listingFromCover (source.elements.map labels.backward) (fun indexing =>
    List.mem_map.mpr ⟨labels.forward indexing,source.complete _,labels.left_inverse indexing⟩)

theorem marked_tower_finite_native_ENTIRE_ALL_child_indexings_J_factorial :
    finiteCardinality ⟨markedTowerFiniteNativeChildIndexingListing frame⟩=
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) := by
  let labels := markedTowerFiniteNativeChildIndexingPermutationLabels frame
  rw [cardinality_bijection _
    ⟨labelIsoListing (subtypeListing frame.vertices (markedTowerPhysicalChildSlots frame))⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse,
    cardinality_from_listing, label_iso_listing_factorial,subtypeListing_length]
  rfl

variable (fuel : Nat) (vertices : FiniteListing C) (header : C) (ret : Option C)
variable (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
  (markedTowerPhysicalChildSlots frame) (ret.map frame.owner))

abbrev MarkedTowerFiniteNamedNativeContents :=
  Sigma (fun indexing : MarkedTowerFiniteNativeChildIndexing frame =>
    {contents : MarkedTowerFiniteNativeNumericContents fuel vertices frame marks ret colors indexing //
      MarkedTowerFiniteNativeNumericContentsAccepted fuel vertices frame header marks ret colors indexing contents})

noncomputable def markedTowerFiniteNamedNativeContentsListing :
    FiniteListing (MarkedTowerFiniteNamedNativeContents frame marks fuel vertices header ret colors) :=
  sigmaListing (markedTowerFiniteNativeChildIndexingListing frame) (fun indexing =>
    markedTowerFiniteNativeAcceptedNumericContentsListing fuel vertices frame header marks ret colors indexing)

noncomputable def markedTowerFiniteNamedNativePhysicalProductLabels :
    LabelIso (MarkedTowerFiniteNamedNativeContents frame marks fuel vertices header ret colors)
      ({contents : MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks ret //
        MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices frame header marks ret contents} ×
        MarkedTowerFiniteNativeChildIndexing frame) where
  forward node :=
    ((markedTowerFiniteNativeAcceptedPhysicalNumericContentsLabels fuel vertices frame header marks ret colors node.fst).backward node.snd,node.fst)
  backward node :=
    ⟨node.2,(markedTowerFiniteNativeAcceptedPhysicalNumericContentsLabels fuel vertices frame header marks ret colors node.2).forward node.1⟩
  left_inverse := by
    intro ⟨indexing,contents⟩
    exact Sigma.ext rfl (heq_of_eq
      ((markedTowerFiniteNativeAcceptedPhysicalNumericContentsLabels fuel vertices frame header marks ret colors indexing).right_inverse contents))
  right_inverse := by
    intro ⟨contents,indexing⟩
    exact Prod.ext
      ((markedTowerFiniteNativeAcceptedPhysicalNumericContentsLabels fuel vertices frame header marks ret colors indexing).left_inverse contents) rfl

theorem marked_tower_finite_native_ENTIRE_complete_child_naming_multiplicity :
    finiteCardinality ⟨markedTowerFiniteNamedNativeContentsListing frame marks fuel vertices header ret colors⟩=
      finiteCardinality ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame header marks ret⟩ *
        Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) := by
  let labels := markedTowerFiniteNamedNativePhysicalProductLabels frame marks fuel vertices header ret colors
  rw [cardinality_bijection _
    ⟨productListing (markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame header marks ret)
      (markedTowerFiniteNativeChildIndexingListing frame)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse,
    cardinality_product ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame header marks ret⟩
      ⟨markedTowerFiniteNativeChildIndexingListing frame⟩,
    marked_tower_finite_native_ENTIRE_ALL_child_indexings_J_factorial]

abbrev MarkedTowerFiniteNativeFullKey :=
  LevelChildDegreeWord (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) × Fin (frame.vertices.elements.length-1+1)

noncomputable def markedTowerFiniteNamedNativeFullKey
    (node : MarkedTowerFiniteNamedNativeContents frame marks fuel vertices header ret colors) :
    MarkedTowerFiniteNativeFullKey frame :=
  levelActualNamedChildInputKey frame.vertices node.fst
    ((markedTowerFiniteNativePhysicalNumericContentsLabels fuel vertices frame marks ret colors node.fst).backward node.snd.val).fst

theorem marked_tower_finite_native_ENTIRE_named_FULL_key_selection
    (node : MarkedTowerFiniteNamedNativeContents frame marks fuel vertices header ret colors)
    (key : MarkedTowerFiniteNativeFullKey frame) :
    LevelCanonicalNamedChildSelection (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks))
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) (ret.map frame.owner).isSome
      key.1 key.2.val node.snd.val.fst ↔ markedTowerFiniteNamedNativeFullKey frame marks fuel vertices header ret colors node=key := by
  let labels := markedTowerFiniteNativePhysicalNumericContentsLabels fuel vertices frame marks ret colors node.fst
  let contents := labels.backward node.snd.val
  have selected : LevelCanonicalNamedChildSelection (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks))
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) (ret.map frame.owner).isSome
      key.1 key.2.val (labels.forward contents).fst ↔
      levelActualNamedChildInputKey frame.vertices node.fst contents.fst=key :=
    (level_named_canonical_graph_selection frame.vertices colors node.fst key.1 key.2.val contents.fst).trans
      (level_actual_named_child_input_key_selection frame.vertices node.fst contents.fst key).symm
  rw [labels.right_inverse] at selected
  exact selected

noncomputable def markedTowerFiniteNamedNativeFullKeyFiberListing (key : MarkedTowerFiniteNativeFullKey frame) :=
  tagFiberListing (markedTowerFiniteNamedNativeContentsListing frame marks fuel vertices header ret colors)
    (markedTowerFiniteNamedNativeFullKey frame marks fuel vertices header ret colors) key

theorem marked_tower_finite_native_ENTIRE_ALL_FULL_key_fibers_count :
    ((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
        (markedTowerFiniteNamedNativeFullKeyFiberListing frame marks fuel vertices header ret colors key).elements.length)).sum =
      finiteCardinality ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame header marks ret⟩ *
        Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) := by
  have grouped := tag_fiber_size_sum
    (markedTowerFiniteNamedNativeContentsListing frame marks fuel vertices header ret colors)
    (levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
    (markedTowerFiniteNamedNativeFullKey frame marks fuel vertices header ret colors)
  exact grouped.trans ((cardinality_from_listing _ _).symm.trans
    (marked_tower_finite_native_ENTIRE_complete_child_naming_multiplicity frame marks fuel vertices header ret colors))

theorem marked_tower_finite_native_ENTIRE_FULL_key_sum_before_child_naming_division :
    finiteCardinality ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame header marks ret⟩ =
      (((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
        (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
          (markedTowerFiniteNamedNativeFullKeyFiberListing frame marks fuel vertices header ret colors key).elements.length)).sum) /
        Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) := by
  rw [marked_tower_finite_native_ENTIRE_ALL_FULL_key_fibers_count,
    Nat.mul_div_cancel _ (factorial_positive _)]

end CompleteFiniteChildNaming

theorem marked_tower_finite_native_ENTIRE_independent_FULL_key_census
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C) :
    finiteCardinality ⟨markedTowerFiniteIndependentNativePopulationListing (fuel+1) vertices header marks ret⟩=
      ((markedTowerFiniteNativeShapeListing vertices header marks ret).elements.map (fun shape =>
        let frame := markedTowerFiniteEntryShapeFrame vertices shape.val
        (((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
          (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
            (markedTowerFiniteNamedNativeFullKeyFiberListing frame marks fuel vertices header ret shape.property.2 key).elements.length)).sum) /
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))).sum := by
  rw [marked_tower_finite_native_ENTIRE_independent_shape_census]
  apply congrArg List.sum
  apply List.map_congr_left
  intro shape _
  exact marked_tower_finite_native_ENTIRE_FULL_key_sum_before_child_naming_division
    (markedTowerFiniteEntryShapeFrame vertices shape.val) marks fuel vertices header ret shape.property.2

theorem marked_tower_ENTIRE_original_joint_core_finite_native_FULL_key_census
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    finiteCardinality ⟨markedTowerFiniteOriginalJointCoreGraphListing vertices header marks⟩=
      ((markedTowerFiniteNativeShapeListing vertices header marks none).elements.map (fun shape =>
        let frame := markedTowerFiniteEntryShapeFrame vertices shape.val
        (((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
          (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
            (markedTowerFiniteNamedNativeFullKeyFiberListing frame marks (2*vertices.elements.length) vertices header none shape.property.2 key).elements.length)).sum) /
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))).sum := by
  have original := marked_tower_ENTIRE_original_joint_core_independent_finite_native_population_count vertices header marks
  rw [←cardinality_from_listing ⟨markedTowerFiniteOriginalJointCoreGraphListing vertices header marks⟩,
    ←cardinality_from_listing ⟨markedTowerFiniteIndependentNativePopulationListing (2*vertices.elements.length+1) vertices header marks none⟩] at original
  exact original.trans (marked_tower_finite_native_ENTIRE_independent_FULL_key_census
    (2*vertices.elements.length) vertices header marks none)

section LiteralFiniteRecursiveNode
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (ret : Option C)

abbrev markedTowerFiniteNativeChildMarks (q : frame.quotient) :
    Option (SelfcoreTowerCell frame.owner q) → Prop :=
  fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩

abbrev MarkedTowerFiniteNativeRecursiveChildren :=
  ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
    MarkedTowerFiniteIndependentNativePopulation fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
      (some ⟨frame.entry q.val,frame.entryIn q.val⟩) (markedTowerFiniteNativeChildMarks frame marks q.val) (some none)

noncomputable def markedTowerFiniteNativeRecursiveChildrenListing :
    FiniteListing (MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) :=
  generalPiListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)) (fun q =>
    markedTowerFiniteIndependentNativePopulationListing fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
      (some ⟨frame.entry q.val,frame.entryIn q.val⟩) (markedTowerFiniteNativeChildMarks frame marks q.val) (some none))

abbrev MarkedTowerFiniteNativeRecursiveNodeContents :=
  Sigma (fun outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) =>
    MarkedTowerPhysicalNativeSources frame marks (ret.map frame.owner) outer ×
      MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)

noncomputable def markedTowerFiniteNativeRecursiveNodePhysicalContents
    (node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret) :
    MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks ret :=
  ⟨node.fst,node.snd.1,fun q => (node.snd.2 q).val⟩

noncomputable def markedTowerFiniteNativeRecursiveNodeChildren
    (node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret)
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)) :=
  markedTowerFinitePhysicalCodesDecode fuel
    (optionListing (subtypeListing vertices (fun a => frame.owner a=q))) (node.snd.2 ⟨q,fat⟩).val

/-! These are the remaining local physical clauses. Recursive native validity,
body admissibility, pins and internal-core restrictions are supplied by the
independently selected child populations, rather than by a whole-graph index. -/
noncomputable def MarkedTowerFiniteNativeRecursiveNodeCompatible
    (node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret) : Prop :=
  let children := markedTowerFiniteNativeRecursiveNodeChildren fuel vertices frame marks ret node
  let code := markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
    (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node)
  frame.entry frame.root=header ∧
    (∀ q fat,
      Strong (fun a b : SelfcoreTowerCell frame.owner q =>
        markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ∧
      Loopless (fun a b : SelfcoreTowerCell frame.owner q =>
        markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ∧
      T1T2Collapse (fun a b : SelfcoreTowerCell frame.owner q =>
        markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ⟨frame.entry q,frame.entryIn q⟩) ∧
    (∀ q fat,markedTowerPhysicalTreeRelation (children q fat)=
      returnRelation (markedTowerPhysicalTreeRelation code)
        (fun a => frame.owner a=q) ⟨frame.entry q,frame.entryIn q⟩) ∧
    (∀ q,q≠frame.root → ∀ S e,
      HierarchyDescent (markedTowerPhysicalTreeInternal frame children) (fun a => frame.owner a=q) (frame.entry q) S e →
      (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a)

noncomputable def markedTowerFiniteAcceptedNativeContentsChild
    (contents : {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks ret //
      MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices frame header marks ret contents})
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q}) :
    MarkedTowerFiniteIndependentNativePopulation fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
      (some ⟨frame.entry q.val,frame.entryIn q.val⟩) (markedTowerFiniteNativeChildMarks frame marks q.val) (some none) := by
  refine ⟨contents.val.snd.2 q,?_,
    (contents.property.2.1 q.val q.property).2,(contents.property.2.2.1 q.val q.property).2,?_,?_⟩
  · exact (marked_tower_physical_native_ENTIRE_mark_predicate_transport _ _ _ _
      (fun v => by cases v <;> rfl)).mp (contents.property.1.2 q.val q.property)
  · apply Eq.mp _ (contents.property.2.2.2.1.2 q.val q.property)
    congr 1
    funext v
    cases v <;> rfl
  · apply Eq.mp _ (contents.property.2.2.2.2.2 q.val q.property)
    congr 1
    funext v
    cases v <;> rfl

theorem marked_tower_finite_native_ENTIRE_ALL_child_literal_code
    (contents : {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks ret //
      MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices frame header marks ret contents})
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q}) :
    (markedTowerFiniteAcceptedNativeContentsChild fuel vertices frame header marks ret contents q).val=contents.val.snd.2 q := rfl

theorem marked_tower_finite_native_ENTIRE_ALL_child_actual_return_graph
    (contents : {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks ret //
      MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices frame header marks ret contents})
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q}) :
    markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
      (markedTowerFiniteAcceptedNativeContentsChild fuel vertices frame header marks ret contents q).val)=
      returnRelation (markedTowerPhysicalTreeRelation
        (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret contents.val))
        (fun a => frame.owner a=q.val) ⟨frame.entry q.val,frame.entryIn q.val⟩ :=
  (contents.property.2.2.1 q.val q.property).1

noncomputable def markedTowerFiniteAcceptedNativeContentsToRecursiveNode
    (contents : {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks ret //
      MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices frame header marks ret contents}) :
    {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
      MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node} :=
  ⟨⟨contents.val.fst,contents.val.snd.1,
      markedTowerFiniteAcceptedNativeContentsChild fuel vertices frame header marks ret contents⟩,
    contents.property.2.2.2.1.1,fun q fat => (contents.property.2.1 q fat).1,
    fun q fat => (contents.property.2.2.1 q fat).1,contents.property.2.2.2.2.1⟩

theorem marked_tower_finite_native_ENTIRE_recursive_node_accepted
    (node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret)
    (compatible : MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node) :
    MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices frame header marks ret
      (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node) := by
  let contents := markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node
  let physical : MarkedTowerPhysicalNativeContents frame marks (ret.map frame.owner) :=
    ⟨node.fst,node.snd.1,fun q => markedTowerFiniteNativeRecursiveNodeChildren fuel vertices frame marks ret node q.val q.property⟩
  have native := (marked_tower_physical_native_ENTIRE_independent_contents_recursive_iff frame marks ret physical).mpr
    (fun q => (marked_tower_physical_native_ENTIRE_mark_predicate_transport _ _ _ _
      (fun v => by cases v <;> rfl)).mp (node.snd.2 q).property.1)
  refine ⟨native,?_,?_,?_,?_⟩
  · intro q fat
    exact ⟨compatible.2.1 q fat,(node.snd.2 ⟨q,fat⟩).property.2.1⟩
  · intro q fat
    exact ⟨compatible.2.2.1 q fat,(node.snd.2 ⟨q,fat⟩).property.2.2.1⟩
  · refine ⟨compatible.1,?_⟩
    intro q fat
    apply Eq.mp _ (node.snd.2 ⟨q,fat⟩).property.2.2.2.1
    congr 1
    funext v
    cases v <;> rfl
  · refine ⟨compatible.2.2.2,?_⟩
    intro q fat
    apply Eq.mp _ (node.snd.2 ⟨q,fat⟩).property.2.2.2.2
    congr 1
    funext v
    cases v <;> rfl

noncomputable def markedTowerFiniteRecursiveNodeToAcceptedNativeContents
    (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
      MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node}) :
    {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks ret //
      MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices frame header marks ret contents} :=
  ⟨markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node.val,
    marked_tower_finite_native_ENTIRE_recursive_node_accepted fuel vertices frame header marks ret node.val node.property⟩

noncomputable def markedTowerFiniteAcceptedNativeRecursiveNodeLabels :
    LabelIso
      {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks ret //
        MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices frame header marks ret contents}
      {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
        MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node} where
  forward := markedTowerFiniteAcceptedNativeContentsToRecursiveNode fuel vertices frame header marks ret
  backward := markedTowerFiniteRecursiveNodeToAcceptedNativeContents fuel vertices frame header marks ret
  left_inverse := by
    intro contents
    apply Subtype.ext
    rcases contents with ⟨⟨outer,sources,children⟩,spec⟩
    rfl
  right_inverse := by
    intro node
    apply Subtype.ext
    rcases node with ⟨⟨outer,sources,children⟩,spec⟩
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
    funext q
    apply Subtype.ext
    rfl

variable (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
  (markedTowerPhysicalChildSlots frame) (ret.map frame.owner))
variable (indexing : MarkedTowerFiniteNativeChildIndexing frame)

noncomputable def markedTowerFiniteAcceptedNumericRecursiveNodeLabels :
    LabelIso
      {contents : MarkedTowerFiniteNativeNumericContents fuel vertices frame marks ret colors indexing //
        MarkedTowerFiniteNativeNumericContentsAccepted fuel vertices frame header marks ret colors indexing contents}
      {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
        MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node} :=
  (markedTowerFiniteNativeAcceptedPhysicalNumericContentsLabels fuel vertices frame header marks ret colors indexing).symm.trans
    (markedTowerFiniteAcceptedNativeRecursiveNodeLabels fuel vertices frame header marks ret)

noncomputable def markedTowerFiniteNativeRecursiveNodeContentsListing :
    FiniteListing (MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret) :=
  sigmaListing (levelMarkedFlatGraphListing frame.vertices frame.root
    (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q)
    (ret.map frame.owner)) (fun outer =>
      productListing (generalPiListing
        (subtypeListing (productListing frame.vertices frame.vertices) (fun p => outer.val p.1 p.2))
        (fun arc =>
          let cells := subtypeListing vertices (fun a => frame.owner a=arc.val.1)
          subtypeListing (predicateListing cells.elements cells.complete) (fun selected => ∃ a,selected a)))
        (markedTowerFiniteNativeRecursiveChildrenListing fuel vertices frame marks))

noncomputable def markedTowerFiniteNativeCompatibleRecursiveNodeListing :=
  subtypeListing (markedTowerFiniteNativeRecursiveNodeContentsListing fuel vertices frame marks ret)
    (MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret)

noncomputable def markedTowerFiniteNativeRecursiveFULLKeyFiberListing (key : MarkedTowerFiniteNativeFullKey frame) :=
  tagFiberListing (markedTowerFiniteNativeCompatibleRecursiveNodeListing fuel vertices frame header marks ret)
    (fun node => levelActualNamedChildInputKey frame.vertices indexing node.val.fst) key

noncomputable def markedTowerFiniteNativeNumericRecursiveFULLKeyLabels (key : MarkedTowerFiniteNativeFullKey frame) :
    LabelIso
      {contents : {contents : MarkedTowerFiniteNativeNumericContents fuel vertices frame marks ret colors indexing //
          MarkedTowerFiniteNativeNumericContentsAccepted fuel vertices frame header marks ret colors indexing contents} //
        markedTowerFiniteNamedNativeFullKey frame marks fuel vertices header ret colors ⟨indexing,contents⟩=key}
      {node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
          MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node} //
        levelActualNamedChildInputKey frame.vertices indexing node.val.fst=key} :=
  markedSubtypeLabels (markedTowerFiniteAcceptedNumericRecursiveNodeLabels fuel vertices frame header marks ret colors indexing) _ _
    (fun _ => Iff.rfl)

end LiteralFiniteRecursiveNode

section CompleteFiniteRecursiveFULLKeyCensus
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (fuel : Nat) (vertices : FiniteListing C) (header : C) (ret : Option C)
variable (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
  (markedTowerPhysicalChildSlots frame) (ret.map frame.owner))
variable (key : MarkedTowerFiniteNativeFullKey frame)

def markedTowerFiniteNamedNativeFullKeyIndexSplitLabels :
    LabelIso
      (TagFiber (markedTowerFiniteNamedNativeFullKey frame marks fuel vertices header ret colors) key)
      (Sigma (fun indexing : MarkedTowerFiniteNativeChildIndexing frame =>
        {contents : {contents : MarkedTowerFiniteNativeNumericContents fuel vertices frame marks ret colors indexing //
            MarkedTowerFiniteNativeNumericContentsAccepted fuel vertices frame header marks ret colors indexing contents} //
          markedTowerFiniteNamedNativeFullKey frame marks fuel vertices header ret colors ⟨indexing,contents⟩=key})) where
  forward node := ⟨node.val.fst,node.val.snd,node.property⟩
  backward node := ⟨⟨node.fst,node.snd.val⟩,node.snd.property⟩
  left_inverse := by rintro ⟨⟨indexing,contents⟩,same⟩; rfl
  right_inverse := by rintro ⟨indexing,⟨contents,same⟩⟩; rfl

noncomputable def markedTowerFiniteNamedNativeRecursiveFULLKeyLabels :
    LabelIso
      (TagFiber (markedTowerFiniteNamedNativeFullKey frame marks fuel vertices header ret colors) key)
      (Sigma (fun indexing : MarkedTowerFiniteNativeChildIndexing frame =>
        {node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
            MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node} //
          levelActualNamedChildInputKey frame.vertices indexing node.val.fst=key})) :=
  (markedTowerFiniteNamedNativeFullKeyIndexSplitLabels frame marks fuel vertices header ret colors key).trans
    (sigmaFiberwiseLabels _ _ (fun indexing =>
      markedTowerFiniteNativeNumericRecursiveFULLKeyLabels fuel vertices frame header marks ret colors indexing key))

theorem marked_tower_finite_native_ENTIRE_FULL_key_recursive_population_count :
    (markedTowerFiniteNamedNativeFullKeyFiberListing frame marks fuel vertices header ret colors key).elements.length=
      ((markedTowerFiniteNativeChildIndexingListing frame).elements.map (fun indexing =>
        (markedTowerFiniteNativeRecursiveFULLKeyFiberListing fuel vertices frame header marks ret indexing key).elements.length)).sum := by
  let labels := markedTowerFiniteNamedNativeRecursiveFULLKeyLabels frame marks fuel vertices header ret colors key
  let indices := markedTowerFiniteNativeChildIndexingListing frame
  let fibers := fun indexing => markedTowerFiniteNativeRecursiveFULLKeyFiberListing fuel vertices frame header marks ret indexing key
  have counted := cardinality_bijection
    ⟨markedTowerFiniteNamedNativeFullKeyFiberListing frame marks fuel vertices header ret colors key⟩
    ⟨sigmaListing indices fibers⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_from_listing] at counted
  rw [cardinality_sigma indices (fun indexing => ⟨fibers indexing⟩)] at counted
  exact counted.trans (congrArg List.sum (List.map_congr_left (fun indexing _ => cardinality_from_listing _ (fibers indexing))))

end CompleteFiniteRecursiveFULLKeyCensus

theorem marked_tower_ENTIRE_original_joint_core_recursive_native_FULL_key_census
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    finiteCardinality ⟨markedTowerFiniteOriginalJointCoreGraphListing vertices header marks⟩=
      ((markedTowerFiniteNativeShapeListing vertices header marks none).elements.map (fun shape =>
        let frame := markedTowerFiniteEntryShapeFrame vertices shape.val
        (((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
          (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
            ((markedTowerFiniteNativeChildIndexingListing frame).elements.map (fun indexing =>
              (markedTowerFiniteNativeRecursiveFULLKeyFiberListing (2*vertices.elements.length) vertices frame header marks none indexing key).elements.length)).sum)).sum) /
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))).sum := by
  rw [marked_tower_ENTIRE_original_joint_core_finite_native_FULL_key_census]
  apply congrArg List.sum
  apply List.map_congr_left
  intro shape _
  apply congrArg (fun numerator => numerator / Factorial
    (selectionSize (markedTowerFiniteEntryShapeFrame vertices shape.val).vertices.elements
      (markedTowerPhysicalChildSlots (markedTowerFiniteEntryShapeFrame vertices shape.val))))
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  exact marked_tower_finite_native_ENTIRE_FULL_key_recursive_population_count
    (markedTowerFiniteEntryShapeFrame vertices shape.val) marks (2*vertices.elements.length) vertices header none shape.property.2 key

end ReducibleFlow.Formal


/-! Original root-boundary source fibers, scalar lifts and native FULL-key census. -/

namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}

section FiniteRootSourceFibers
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop)

noncomputable def markedTowerFiniteRootDecodedChildren
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :=
  markedTowerFinitePhysicalCodesDecode fuel
    (optionListing (subtypeListing vertices (fun a => frame.owner a=q))) (children ⟨q,fat⟩).val

noncomputable def MarkedTowerFiniteRootChildrenSpec
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) : Prop :=
  let decoded := markedTowerFiniteRootDecodedChildren fuel vertices frame marks children
  (∀ q fat,
    Strong (fun a b : SelfcoreTowerCell frame.owner q => markedTowerPhysicalTreeRelation (decoded q fat) (some a) (some b)) ∧
    Loopless (fun a b : SelfcoreTowerCell frame.owner q => markedTowerPhysicalTreeRelation (decoded q fat) (some a) (some b)) ∧
    T1T2Collapse (fun a b : SelfcoreTowerCell frame.owner q => markedTowerPhysicalTreeRelation (decoded q fat) (some a) (some b))
      ⟨frame.entry q,frame.entryIn q⟩) ∧
  (∀ q fat a,markedTowerPhysicalTreeRelation (decoded q fat) none (some a) ↔ a=⟨frame.entry q,frame.entryIn q⟩) ∧
  (∀ q,q≠frame.root → ∀ S e,
    HierarchyDescent (markedTowerPhysicalTreeInternal frame decoded) (fun a => frame.owner a=q) (frame.entry q) S e →
    (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a)

noncomputable def markedTowerFiniteRootIndependentChildrenListing :=
  subtypeListing (markedTowerFiniteNativeRecursiveChildrenListing fuel vertices frame marks)
    (MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks)

variable (outer : MarkedTowerPhysicalNativeOuter frame marks none)

abbrev MarkedTowerFiniteRootSourceTargets (q : frame.quotient) :=
  {r : frame.quotient // outer.val q r}

noncomputable def markedTowerFiniteRootSourceTargetsListing (q : frame.quotient) :=
  subtypeListing frame.vertices (fun r => outer.val q r)

abbrev MarkedTowerFiniteRootSourceRows :=
  ∀ q : frame.quotient,
    {sources : SelfcoreTowerCell frame.owner q → MarkedTowerFiniteRootSourceTargets frame marks outer q → Prop //
      ∀ r,∃ a,sources a r}

noncomputable def markedTowerFiniteRootSourceRowsLabels :
    LabelIso (MarkedTowerPhysicalNativeSources frame marks none outer)
      (MarkedTowerFiniteRootSourceRows frame marks outer) where
  forward sources q := ⟨fun a r => (sources ⟨(q,r.val),r.property⟩).val a,
    fun r => (sources ⟨(q,r.val),r.property⟩).property⟩
  backward rows arc := ⟨fun a => (rows arc.val.1).val a ⟨arc.val.2,arc.property⟩,
    (rows arc.val.1).property ⟨arc.val.2,arc.property⟩⟩
  left_inverse := by intro sources; funext arc; apply Subtype.ext; rfl
  right_inverse := by intro rows; funext q; apply Subtype.ext; rfl

noncomputable def MarkedTowerFiniteRootSourceCoverage
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (rows : MarkedTowerFiniteRootSourceRows frame marks outer) : Prop :=
  ∀ q fat a,(∃ r,(rows q).val a r) ↔
    markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none

 theorem marked_tower_finite_root_ENTIRE_literal_source_row
    (sources : MarkedTowerPhysicalNativeSources frame marks none outer)
    (q : frame.quotient) (a : SelfcoreTowerCell frame.owner q) :
    (∃ arc : SelfcoreTowerArc outer.val,∃ ha : frame.owner a.val=arc.val.1,
      arc.val.2≠q ∧ (sources arc).val ⟨a.val,ha⟩) ↔
      ∃ r,((markedTowerFiniteRootSourceRowsLabels frame marks outer).forward sources q).val a r := by
  constructor
  · rintro ⟨⟨⟨s,r⟩,edge⟩,ha,_,hit⟩
    have same : s=q := ha.symm.trans a.property
    subst s
    exact ⟨⟨r,edge⟩,hit⟩
  · rintro ⟨r,hit⟩
    exact ⟨⟨(q,r.val),r.property⟩,a.property,
      (fun same => outer.property.loopless q (by change r.val=q at same; exact Eq.mp (congrArg (fun target => outer.val q target) same) r.property)),hit⟩

 theorem marked_tower_finite_root_ENTIRE_child_none_loopless
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    ¬ markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) none none := by
  let child := children ⟨q,fat⟩
  let code := markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat
  have body : MarkedTowerPhysicalTreeBodyAdmissible code := child.property.2.1
  change ¬ markedTowerPhysicalTreeRelation code none none
  generalize same : code=physical at body ⊢
  cases physical with
  | node level sources nested =>
    rw [← marked_tower_physical_tree_ENTIRE_independent_inflation
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q))) level sources nested body]
    exact single_entry_inflation_loopless _ none

 theorem marked_tower_finite_root_ENTIRE_local_compatibility_iff
    (header : C) (root : frame.entry frame.root=header)
    (sources : MarkedTowerPhysicalNativeSources frame marks none outer)
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) :
    MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks none ⟨outer,sources,children⟩ ↔
      MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children ∧
      MarkedTowerFiniteRootSourceCoverage fuel vertices frame marks outer children
        ((markedTowerFiniteRootSourceRowsLabels frame marks outer).forward sources) := by
  let decoded := markedTowerFiniteRootDecodedChildren fuel vertices frame marks children
  let actual := markedTowerPhysicalNativeContentsFrame frame marks none outer
  let code := MarkedTowerPhysicalTreeCode.node actual sources decoded
  have exterior : ∀ q (a : SelfcoreTowerCell frame.owner q),
      (∃ b,¬ (frame.owner b=q) ∧ markedTowerPhysicalTreeRelation code a.val b) ↔
        ∃ r,((markedTowerFiniteRootSourceRowsLabels frame marks outer).forward sources q).val a r := by
    intro q a
    exact (marked_tower_physical_ENTIRE_exterior_source_columns actual sources decoded q a.val a.property).trans
      (marked_tower_finite_root_ENTIRE_literal_source_row frame marks outer sources q a)
  constructor
  · intro compatible
    refine ⟨⟨compatible.2.1,?_,compatible.2.2.2⟩,?_⟩
    · intro q fat a
      have returned := congrFun (congrFun (compatible.2.2.1 q fat) none) (some a)
      exact Iff.of_eq returned
    · intro q fat a
      have returned := congrFun (congrFun (compatible.2.2.1 q fat) (some a)) none
      exact (exterior q a).symm.trans (Iff.of_eq returned.symm)
  · rintro ⟨⟨body,row,core⟩,coverage⟩
    refine ⟨root,body,?_,core⟩
    intro q fat
    funext a b
    apply propext
    cases a with
    | none =>
      cases b with
      | none => exact ⟨fun edge => False.elim (marked_tower_finite_root_ENTIRE_child_none_loopless fuel vertices frame marks children q fat edge),False.elim⟩
      | some b => exact row q fat b
    | some a =>
      cases b with
      | none => exact (coverage q fat a).symm.trans (exterior q a).symm
      | some b =>
        change markedTowerPhysicalTreeRelation (decoded q fat) (some a) (some b) ↔
          (markedTowerPhysicalTreeInternal actual decoded a.val b.val ∨ _)
        have inside := marked_tower_physical_tree_internal_ALL_cell_edges actual decoded q fat a b
        constructor
        · intro edge; exact Or.inl (inside.mpr edge)
        · rintro (edge | ⟨different,_,_⟩)
          · exact inside.mp edge
          · exact False.elim (different (a.property.trans b.property.symm))

section CountedRootSources
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)

abbrev MarkedTowerFiniteRootCellSources (q : frame.quotient) :=
  {sources : SelfcoreTowerCell frame.owner q → MarkedTowerFiniteRootSourceTargets frame marks outer q → Prop //
    (∀ r,∃ a,sources a r) ∧ ∀ fat a,(∃ r,sources a r) ↔
      markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none}

noncomputable def markedTowerFiniteRootCellSourcesListing (q : frame.quotient) :
    FiniteListing (MarkedTowerFiniteRootCellSources fuel vertices frame marks outer children q) :=
  subtypeListing (generalPiListing (subtypeListing vertices (fun a => frame.owner a=q))
    (fun _ => predicateListing (markedTowerFiniteRootSourceTargetsListing frame marks outer q).elements
      (markedTowerFiniteRootSourceTargetsListing frame marks outer q).complete)) _

noncomputable def markedTowerFiniteRootCoveredRowsCellLabels :
    LabelIso
      {rows : MarkedTowerFiniteRootSourceRows frame marks outer //
        MarkedTowerFiniteRootSourceCoverage fuel vertices frame marks outer children rows}
      (∀ q,MarkedTowerFiniteRootCellSources fuel vertices frame marks outer children q) where
  forward rows q := ⟨(rows.val q).val,(rows.val q).property,rows.property q⟩
  backward cells := ⟨fun q => ⟨(cells q).val,(cells q).property.1⟩,fun q => (cells q).property.2⟩
  left_inverse := by intro rows; apply Subtype.ext; funext q; apply Subtype.ext; rfl
  right_inverse := by intro cells; funext q; apply Subtype.ext; rfl

noncomputable def markedTowerFiniteRootCellShootersListing (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :=
  subtypeListing (subtypeListing vertices (fun a => frame.owner a=q))
    (fun a => markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none)

noncomputable def markedTowerFiniteRootFatCellIncidenceLabels (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    LabelIso (MarkedTowerFiniteRootCellSources fuel vertices frame marks outer children q)
      (ExitLiftEdges (MarkedTowerFiniteRootSourceTargets frame marks outer q)
        {a : SelfcoreTowerCell frame.owner q //
          markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none}
        (fun _ => True)) where
  forward sources := ⟨fun a r => sources.val a.val r,
    (by intro r; obtain ⟨a,edge⟩ := sources.property.1 r; exact ⟨⟨a,(sources.property.2 fat a).mp ⟨r,edge⟩⟩,edge⟩),
    (by intro a _; exact (sources.property.2 fat a.val).mpr a.property)⟩
  backward edges := ⟨fun a r => ∃ shot,edges.val ⟨a,shot⟩ r,
    (by intro r; obtain ⟨a,edge⟩ := edges.property.1 r; exact ⟨a.val,a.property,edge⟩),
    (by intro other a; constructor; rintro ⟨r,shot,_⟩; exact shot; intro shot
        obtain ⟨r,edge⟩ := edges.property.2 ⟨a,shot⟩ trivial; exact ⟨r,shot,edge⟩)⟩
  left_inverse := by
    intro sources
    apply Subtype.ext
    funext a r
    apply propext
    exact ⟨fun ⟨_,edge⟩ => edge,fun edge => ⟨(sources.property.2 fat a).mp ⟨r,edge⟩,edge⟩⟩
  right_inverse := by
    intro edges
    apply Subtype.ext
    funext a r
    apply propext
    exact ⟨fun ⟨_,edge⟩ => edge,fun edge => ⟨a.property,edge⟩⟩

theorem marked_tower_finite_root_ENTIRE_fat_source_scalar_lift (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    (finiteCardinality ⟨markedTowerFiniteRootCellSourcesListing fuel vertices frame marks outer children q⟩ : Int)=
      standaloneSelfcoreLift (levelActualNonReturnDegree frame.vertices outer.val none q) 0
        (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat).elements.length := by
  let rows := markedTowerFiniteRootSourceTargetsListing frame marks outer q
  let shooters := markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat
  let labels := markedTowerFiniteRootFatCellIncidenceLabels fuel vertices frame marks outer children q fat
  have counted := cardinality_bijection
    ⟨markedTowerFiniteRootCellSourcesListing fuel vertices frame marks outer children q⟩
    ⟨exitLiftEdgesListing rows shooters (fun _ => True)⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [counted]
  have scalar := tower_exit_placement_scalar_formula rows shooters (fun _ => False)
  have same : (fun _ : {a : SelfcoreTowerCell frame.owner q //
      markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none} => True)=
      (fun _ => ¬ False) := by funext a; exact propext ⟨fun _ h => h,fun _ => trivial⟩
  rw [same]
  have free : (subtypeListing shooters (fun _ => False)).elements.length=0 := by
    rw [selection_size_listing]; simp [selectionSize]
  have mandatory : (subtypeListing shooters (fun _ => ¬ False)).elements.length=shooters.elements.length := by
    rw [selection_size_listing]; simp [selectionSize]
  have degree : rows.elements.length=levelActualNonReturnDegree frame.vertices outer.val none q := by
    change (markedTowerFiniteRootSourceTargetsListing frame marks outer q).elements.length=_
    rw [markedTowerFiniteRootSourceTargetsListing,selection_size_listing]
    simp [levelActualNonReturnDegree]
  rw [free,mandatory,degree] at scalar
  exact scalar

noncomputable def markedTowerFiniteRootSingletonCellSources (q : frame.quotient) (thin : ¬ MarkedTowerPhysicalCellFat frame q) :
    MarkedTowerFiniteRootCellSources fuel vertices frame marks outer children q :=
  ⟨fun _ _ => True,fun _ => ⟨⟨frame.entry q,frame.entryIn q⟩,trivial⟩,fun fat => False.elim (thin fat)⟩

theorem marked_tower_finite_root_ENTIRE_singleton_cell_source_unique (q : frame.quotient) (thin : ¬ MarkedTowerPhysicalCellFat frame q)
    (sources : MarkedTowerFiniteRootCellSources fuel vertices frame marks outer children q) :
    sources=markedTowerFiniteRootSingletonCellSources fuel vertices frame marks outer children q thin := by
  apply Subtype.ext
  funext a r
  apply propext
  constructor
  · intro _; trivial
  · intro _
    obtain ⟨b,edge⟩ := sources.property.1 r
    have same : b=a := by
      apply Subtype.ext
      apply Classical.byContradiction
      intro different
      exact thin ⟨b.val,a.val,b.property,a.property,different⟩
    exact Eq.mp (congrArg (fun v => sources.val v r) same) edge

theorem marked_tower_finite_root_ENTIRE_singleton_cell_source_count (q : frame.quotient) (thin : ¬ MarkedTowerPhysicalCellFat frame q) :
    finiteCardinality ⟨markedTowerFiniteRootCellSourcesListing fuel vertices frame marks outer children q⟩=1 := by
  have counted := cardinality_bijection
    ⟨markedTowerFiniteRootCellSourcesListing fuel vertices frame marks outer children q⟩ ⟨unitListing⟩
    (fun _ => ()) (fun _ => markedTowerFiniteRootSingletonCellSources fuel vertices frame marks outer children q thin)
    (fun sources => (marked_tower_finite_root_ENTIRE_singleton_cell_source_unique fuel vertices frame marks outer children q thin sources).symm)
    (fun _ => rfl)
  exact counted.trans (cardinality_from_listing ⟨unitListing⟩ unitListing)

noncomputable def markedTowerFiniteRootCellScalarLift (q : frame.quotient) : Int :=
  if fat : MarkedTowerPhysicalCellFat frame q then
    standaloneSelfcoreLift (levelActualNonReturnDegree frame.vertices outer.val none q) 0
      (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat).elements.length
  else 1

theorem marked_tower_finite_root_ENTIRE_ALL_cell_source_scalar_lift (q : frame.quotient) :
    (finiteCardinality ⟨markedTowerFiniteRootCellSourcesListing fuel vertices frame marks outer children q⟩ : Int)=
      markedTowerFiniteRootCellScalarLift fuel vertices frame marks outer children q := by
  unfold markedTowerFiniteRootCellScalarLift
  split
  · rename_i fat
    exact marked_tower_finite_root_ENTIRE_fat_source_scalar_lift fuel vertices frame marks outer children q fat
  · rename_i thin
    rw [marked_tower_finite_root_ENTIRE_singleton_cell_source_count fuel vertices frame marks outer children q thin]
    rfl

noncomputable def markedTowerFiniteRootCoveredCellProductListing :=
  generalPiListing frame.vertices (markedTowerFiniteRootCellSourcesListing fuel vertices frame marks outer children)

theorem marked_tower_finite_root_ENTIRE_ALL_source_scalar_lift_product :
    (finiteCardinality ⟨markedTowerFiniteRootCoveredCellProductListing fuel vertices frame marks outer children⟩ : Int)=
      (frame.vertices.elements.map (markedTowerFiniteRootCellScalarLift fuel vertices frame marks outer children)).prod := by
  rw [cardinality_pi_general frame.vertices
    (fun q => ⟨markedTowerFiniteRootCellSourcesListing fuel vertices frame marks outer children q⟩),← product_map_nat_cast]
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  exact marked_tower_finite_root_ENTIRE_ALL_cell_source_scalar_lift fuel vertices frame marks outer children q

end CountedRootSources
section WholeRootLiftCensus
variable (header : C) (root : frame.entry frame.root=header)

abbrev MarkedTowerFiniteRootLiftContents :=
  Sigma (fun outer : MarkedTowerPhysicalNativeOuter frame marks none =>
    Sigma (fun children : {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks //
        MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children} =>
      ∀ q,MarkedTowerFiniteRootCellSources fuel vertices frame marks outer children.val q))

noncomputable def markedTowerFiniteRootLiftContentsLabels :
    LabelIso
      {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks none //
        MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks none node}
      (MarkedTowerFiniteRootLiftContents fuel vertices frame marks) where
  forward node :=
    let spec := (marked_tower_finite_root_ENTIRE_local_compatibility_iff fuel vertices frame marks node.val.fst header root
      node.val.snd.1 node.val.snd.2).mp node.property
    ⟨node.val.fst,⟨node.val.snd.2,spec.1⟩,
      (markedTowerFiniteRootCoveredRowsCellLabels fuel vertices frame marks node.val.fst node.val.snd.2).forward
        ⟨(markedTowerFiniteRootSourceRowsLabels frame marks node.val.fst).forward node.val.snd.1,spec.2⟩⟩
  backward contents := by
    let covered := (markedTowerFiniteRootCoveredRowsCellLabels fuel vertices frame marks contents.fst contents.snd.fst.val).backward contents.snd.snd
    let sources := (markedTowerFiniteRootSourceRowsLabels frame marks contents.fst).backward covered.val
    refine ⟨⟨contents.fst,sources,contents.snd.fst.val⟩,?_⟩
    apply (marked_tower_finite_root_ENTIRE_local_compatibility_iff fuel vertices frame marks contents.fst header root sources contents.snd.fst.val).mpr
    refine ⟨contents.snd.fst.property,?_⟩
    change MarkedTowerFiniteRootSourceCoverage fuel vertices frame marks contents.fst contents.snd.fst.val
      ((markedTowerFiniteRootSourceRowsLabels frame marks contents.fst).forward
        ((markedTowerFiniteRootSourceRowsLabels frame marks contents.fst).backward covered.val))
    rw [(markedTowerFiniteRootSourceRowsLabels frame marks contents.fst).right_inverse]
    exact covered.property
  left_inverse := by
    rintro ⟨⟨outer,sources,children⟩,compatible⟩
    apply Subtype.ext
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
    let spec := (marked_tower_finite_root_ENTIRE_local_compatibility_iff fuel vertices frame marks outer header root sources children).mp compatible
    let covered := (⟨(markedTowerFiniteRootSourceRowsLabels frame marks outer).forward sources,spec.2⟩ :
      {rows : MarkedTowerFiniteRootSourceRows frame marks outer // MarkedTowerFiniteRootSourceCoverage fuel vertices frame marks outer children rows})
    change (markedTowerFiniteRootSourceRowsLabels frame marks outer).backward
      (((markedTowerFiniteRootCoveredRowsCellLabels fuel vertices frame marks outer children).backward
        ((markedTowerFiniteRootCoveredRowsCellLabels fuel vertices frame marks outer children).forward covered)).val)=sources
    rw [(markedTowerFiniteRootCoveredRowsCellLabels fuel vertices frame marks outer children).left_inverse]
    exact (markedTowerFiniteRootSourceRowsLabels frame marks outer).left_inverse sources
  right_inverse := by
    rintro ⟨outer,children,cells⟩
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl ?_))
    apply heq_of_eq
    let covered := (markedTowerFiniteRootCoveredRowsCellLabels fuel vertices frame marks outer children.val).backward cells
    change (markedTowerFiniteRootCoveredRowsCellLabels fuel vertices frame marks outer children.val).forward
      ⟨(markedTowerFiniteRootSourceRowsLabels frame marks outer).forward
        ((markedTowerFiniteRootSourceRowsLabels frame marks outer).backward covered.val),_⟩=cells
    have same := (markedTowerFiniteRootSourceRowsLabels frame marks outer).right_inverse covered.val
    refine Eq.trans ?_ ((markedTowerFiniteRootCoveredRowsCellLabels fuel vertices frame marks outer children.val).right_inverse cells)
    apply congrArg (markedTowerFiniteRootCoveredRowsCellLabels fuel vertices frame marks outer children.val).forward
    exact Subtype.ext same

variable (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)

noncomputable def markedTowerFiniteRootNativeOuterFULLKeyListing :=
  tagFiberListing (levelMarkedFlatGraphListing frame.vertices frame.root
    (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q) none)
    (fun outer => levelActualNamedChildInputKey frame.vertices indexing outer) key

abbrev MarkedTowerFiniteRootFULLKeyLiftContents :=
  Sigma (fun outer : {outer : MarkedTowerPhysicalNativeOuter frame marks none //
      levelActualNamedChildInputKey frame.vertices indexing outer=key} =>
    Sigma (fun children : {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks //
        MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children} =>
      ∀ q,MarkedTowerFiniteRootCellSources fuel vertices frame marks outer.val children.val q))

noncomputable def markedTowerFiniteRootFULLKeyLiftContentsLabels :
    LabelIso
      {node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks none //
          MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks none node} //
        levelActualNamedChildInputKey frame.vertices indexing node.val.fst=key}
      (MarkedTowerFiniteRootFULLKeyLiftContents fuel vertices frame marks indexing key) := by
  let first := markedSubtypeLabels (markedTowerFiniteRootLiftContentsLabels fuel vertices frame marks header root)
    (fun node => levelActualNamedChildInputKey frame.vertices indexing node.val.fst=key)
    (fun contents => levelActualNamedChildInputKey frame.vertices indexing contents.fst=key) (fun _ => Iff.rfl)
  let second : LabelIso
      {contents : MarkedTowerFiniteRootLiftContents fuel vertices frame marks //
        levelActualNamedChildInputKey frame.vertices indexing contents.fst=key}
      (MarkedTowerFiniteRootFULLKeyLiftContents fuel vertices frame marks indexing key) := {
    forward contents := ⟨⟨contents.val.fst,contents.property⟩,contents.val.snd⟩
    backward contents := ⟨⟨contents.fst.val,contents.snd⟩,contents.fst.property⟩
    left_inverse := by rintro ⟨⟨outer,children,cells⟩,same⟩; rfl
    right_inverse := by rintro ⟨⟨outer,same⟩,children,cells⟩; rfl }
  exact first.trans second

noncomputable def markedTowerFiniteRootFULLKeyLiftContentsListing :
    FiniteListing (MarkedTowerFiniteRootFULLKeyLiftContents fuel vertices frame marks indexing key) :=
  sigmaListing (markedTowerFiniteRootNativeOuterFULLKeyListing frame marks indexing key) (fun outer =>
    sigmaListing (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks) (fun children =>
      markedTowerFiniteRootCoveredCellProductListing fuel vertices frame marks outer.val children.val))

noncomputable def markedTowerFiniteRootFULLKeyScalarLiftSum : Int :=
  ((markedTowerFiniteRootNativeOuterFULLKeyListing frame marks indexing key).elements.map (fun outer =>
    ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
      (frame.vertices.elements.map (markedTowerFiniteRootCellScalarLift fuel vertices frame marks outer.val children.val)).prod)).sum)).sum

include root in
theorem marked_tower_finite_root_ENTIRE_recursive_FULL_key_scalar_lift_census :
    ((markedTowerFiniteNativeRecursiveFULLKeyFiberListing fuel vertices frame header marks none indexing key).elements.length : Int)=
      markedTowerFiniteRootFULLKeyScalarLiftSum fuel vertices frame marks indexing key := by
  let labels := markedTowerFiniteRootFULLKeyLiftContentsLabels fuel vertices frame marks header root indexing key
  let target := markedTowerFiniteRootFULLKeyLiftContentsListing fuel vertices frame marks indexing key
  let outers := markedTowerFiniteRootNativeOuterFULLKeyListing frame marks indexing key
  let children := markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks
  have counted := cardinality_bijection
    ⟨markedTowerFiniteNativeRecursiveFULLKeyFiberListing fuel vertices frame header marks none indexing key⟩
    ⟨target⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_from_listing] at counted
  have outerCount : finiteCardinality ⟨target⟩=
      (outers.elements.map (fun outer => finiteCardinality
        ⟨sigmaListing children (fun child => markedTowerFiniteRootCoveredCellProductListing fuel vertices frame marks outer.val child.val)⟩)).sum :=
    cardinality_sigma outers
      (fun outer => ⟨sigmaListing children (fun child => markedTowerFiniteRootCoveredCellProductListing fuel vertices frame marks outer.val child.val)⟩) ⟨target⟩
  rw [counted,outerCount,← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro outer _
  have childCount := cardinality_sigma children
    (fun child => ⟨markedTowerFiniteRootCoveredCellProductListing fuel vertices frame marks outer.val child.val⟩)
    ⟨sigmaListing children (fun child => markedTowerFiniteRootCoveredCellProductListing fuel vertices frame marks outer.val child.val)⟩
  rw [childCount,← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro child _
  exact marked_tower_finite_root_ENTIRE_ALL_source_scalar_lift_product fuel vertices frame marks outer.val child.val


noncomputable def markedTowerFiniteRootFULLKeyCellScalarLift
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (q : frame.quotient) : Int :=
  if fat : MarkedTowerPhysicalCellFat frame q then
    standaloneSelfcoreLift
      ((key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)).1.val) 0
      (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat).elements.length
  else 1

noncomputable def markedTowerFiniteRootFULLKeyChildScalarSum : Int :=
  ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
    (frame.vertices.elements.map (markedTowerFiniteRootFULLKeyCellScalarLift fuel vertices frame marks indexing key children.val)).prod)).sum

noncomputable def markedTowerFiniteRootFULLKeyNativeCoefficient : Nat :=
  levelRefinedNativeNamedChildCoefficient (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks))
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) false key.1 key.2.val

theorem marked_tower_finite_root_ENTIRE_FULL_key_cell_degree
    (outer : {outer : MarkedTowerPhysicalNativeOuter frame marks none //
      levelActualNamedChildInputKey frame.vertices indexing outer=key})
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    levelActualNonReturnDegree frame.vertices outer.val.val none q=
      ((key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)).1.val) := by
  let labels := markedTowerPhysicalNativeFatChildIndexLabels frame indexing
  let i := labels.backward ⟨q,fat⟩
  have coordinate := congrArg (fun r : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} => r.val)
    (labels.right_inverse ⟨q,fat⟩)
  change (indexing.forward i).val=q at coordinate
  have selected := (level_actual_named_child_input_key_selection frame.vertices indexing outer.val key).mp outer.property
  have degree := congrArg (fun value : Nat × Bool => value.1) (selected.1 i)
  change bipartiteOutDegree frame.vertices outer.val.val (indexing.forward i).val=(key.1 i).1.val at degree
  rw [coordinate] at degree
  have noneDegree : levelActualNonReturnDegree frame.vertices outer.val.val none q=
      bipartiteOutDegree frame.vertices outer.val.val q := by
    simp [levelActualNonReturnDegree,bipartiteOutDegree]
  exact noneDegree.trans degree

theorem marked_tower_finite_root_ENTIRE_FULL_key_scalar_independence
    (outer : {outer : MarkedTowerPhysicalNativeOuter frame marks none //
      levelActualNamedChildInputKey frame.vertices indexing outer=key})
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (q : frame.quotient) :
    markedTowerFiniteRootCellScalarLift fuel vertices frame marks outer.val children q=
      markedTowerFiniteRootFULLKeyCellScalarLift fuel vertices frame marks indexing key children q := by
  unfold markedTowerFiniteRootCellScalarLift markedTowerFiniteRootFULLKeyCellScalarLift
  split
  · rename_i fat
    rw [marked_tower_finite_root_ENTIRE_FULL_key_cell_degree frame marks indexing key outer q fat]
  · rfl

theorem marked_tower_finite_root_ENTIRE_FULL_key_native_outer_count :
    finiteCardinality ⟨markedTowerFiniteRootNativeOuterFULLKeyListing frame marks indexing key⟩=
      markedTowerFiniteRootFULLKeyNativeCoefficient frame marks key :=
  level_named_input_key_native_count frame.vertices
    (marked_tower_physical_ENTIRE_no_return_slot_colors frame marks) indexing key

theorem marked_tower_finite_root_ENTIRE_FULL_key_native_scalar_factorization :
    markedTowerFiniteRootFULLKeyScalarLiftSum fuel vertices frame marks indexing key=
      (markedTowerFiniteRootFULLKeyNativeCoefficient frame marks key : Int) *
        markedTowerFiniteRootFULLKeyChildScalarSum fuel vertices frame marks indexing key := by
  unfold markedTowerFiniteRootFULLKeyScalarLiftSum
  have same :
      ((markedTowerFiniteRootNativeOuterFULLKeyListing frame marks indexing key).elements.map (fun outer =>
        ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
          (frame.vertices.elements.map (markedTowerFiniteRootCellScalarLift fuel vertices frame marks outer.val children.val)).prod)).sum)).sum=
      ((markedTowerFiniteRootNativeOuterFULLKeyListing frame marks indexing key).elements.map (fun _ =>
        markedTowerFiniteRootFULLKeyChildScalarSum fuel vertices frame marks indexing key)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro outer _
    apply congrArg List.sum
    apply List.map_congr_left
    intro children _
    apply congrArg List.prod
    apply List.map_congr_left
    intro q _
    exact marked_tower_finite_root_ENTIRE_FULL_key_scalar_independence fuel vertices frame marks indexing key outer children.val q
  rw [same]
  have constant : ∀ (items : List {outer : MarkedTowerPhysicalNativeOuter frame marks none //
      levelActualNamedChildInputKey frame.vertices indexing outer=key}) (value : Int),
      (items.map (fun _ => value)).sum=(items.length : Int)*value := by
    intro items value
    induction items with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,ih,Int.add_mul,Int.one_mul]
      exact Int.add_comm _ _
  exact (constant (markedTowerFiniteRootNativeOuterFULLKeyListing frame marks indexing key).elements
    (markedTowerFiniteRootFULLKeyChildScalarSum fuel vertices frame marks indexing key)).trans
      (congrArg (fun count : Nat => (count : Int)*
          markedTowerFiniteRootFULLKeyChildScalarSum fuel vertices frame marks indexing key)
        ((cardinality_from_listing
          ⟨markedTowerFiniteRootNativeOuterFULLKeyListing frame marks indexing key⟩
          (markedTowerFiniteRootNativeOuterFULLKeyListing frame marks indexing key)).symm.trans
          (marked_tower_finite_root_ENTIRE_FULL_key_native_outer_count frame marks indexing key)))

include root in
theorem marked_tower_finite_root_ENTIRE_recursive_FULL_key_native_scalar_census :
    ((markedTowerFiniteNativeRecursiveFULLKeyFiberListing fuel vertices frame header marks none indexing key).elements.length : Int)=
      (markedTowerFiniteRootFULLKeyNativeCoefficient frame marks key : Int) *
        markedTowerFiniteRootFULLKeyChildScalarSum fuel vertices frame marks indexing key :=
  (marked_tower_finite_root_ENTIRE_recursive_FULL_key_scalar_lift_census fuel vertices frame marks header root indexing key).trans
    (marked_tower_finite_root_ENTIRE_FULL_key_native_scalar_factorization fuel vertices frame marks indexing key)

end WholeRootLiftCensus
end FiniteRootSourceFibers

theorem marked_tower_ENTIRE_original_joint_core_recursive_root_scalar_lift_census
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    finiteCardinality ⟨markedTowerFiniteOriginalJointCoreGraphListing vertices header marks⟩=
      ((markedTowerFiniteNativeShapeListing vertices header marks none).elements.map (fun shape =>
        let frame := markedTowerFiniteEntryShapeFrame vertices shape.val
        (((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
          (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
            ((markedTowerFiniteNativeChildIndexingListing frame).elements.map (fun indexing =>
              (markedTowerFiniteRootFULLKeyScalarLiftSum (2*vertices.elements.length) vertices frame marks indexing key).toNat)).sum)).sum) /
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))).sum := by
  rw [marked_tower_ENTIRE_original_joint_core_recursive_native_FULL_key_census]
  apply congrArg List.sum
  apply List.map_congr_left
  intro shape _
  apply congrArg (fun numerator => numerator / Factorial
    (selectionSize (markedTowerFiniteEntryShapeFrame vertices shape.val).vertices.elements
      (markedTowerPhysicalChildSlots (markedTowerFiniteEntryShapeFrame vertices shape.val))))
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  apply congrArg List.sum
  apply List.map_congr_left
  intro indexing _
  have counted := marked_tower_finite_root_ENTIRE_recursive_FULL_key_scalar_lift_census
    (2*vertices.elements.length) vertices (markedTowerFiniteEntryShapeFrame vertices shape.val) marks header shape.property.1 indexing key
  exact (Int.toNat_natCast _).symm.trans (congrArg Int.toNat counted)


theorem marked_tower_ENTIRE_original_joint_core_recursive_root_native_scalar_census
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    finiteCardinality ⟨markedTowerFiniteOriginalJointCoreGraphListing vertices header marks⟩=
      ((markedTowerFiniteNativeShapeListing vertices header marks none).elements.map (fun shape =>
        let frame := markedTowerFiniteEntryShapeFrame vertices shape.val
        (((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
          (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
            ((markedTowerFiniteNativeChildIndexingListing frame).elements.map (fun indexing =>
              ((markedTowerFiniteRootFULLKeyNativeCoefficient frame marks key : Int) *
                markedTowerFiniteRootFULLKeyChildScalarSum (2*vertices.elements.length) vertices frame marks indexing key).toNat)).sum)).sum) /
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))).sum := by
  rw [marked_tower_ENTIRE_original_joint_core_recursive_root_scalar_lift_census]
  apply congrArg List.sum
  apply List.map_congr_left
  intro shape _
  apply congrArg (fun numerator => numerator / Factorial
    (selectionSize (markedTowerFiniteEntryShapeFrame vertices shape.val).vertices.elements
      (markedTowerPhysicalChildSlots (markedTowerFiniteEntryShapeFrame vertices shape.val))))
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  apply congrArg List.sum
  apply List.map_congr_left
  intro indexing _
  exact congrArg Int.toNat (marked_tower_finite_root_ENTIRE_FULL_key_native_scalar_factorization
    (2*vertices.elements.length) vertices (markedTowerFiniteEntryShapeFrame vertices shape.val) marks indexing key)

end ReducibleFlow.Formal


/-! Arbitrary-return recursive native source census with literal inherited physical profiles. -/

namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}

section FiniteReturnedSourceFibers
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))

abbrev MarkedTowerFiniteReturnedSourceTargets (q : frame.quotient) :=
  {r : frame.quotient // outer.val q r}

noncomputable def markedTowerFiniteReturnedSourceTargetsListing (q : frame.quotient) :=
  subtypeListing frame.vertices (fun r => outer.val q r)

abbrev MarkedTowerFiniteReturnedSourceRows :=
  ∀ q : frame.quotient,
    {sources : SelfcoreTowerCell frame.owner q → MarkedTowerFiniteReturnedSourceTargets frame marks ret outer q → Prop //
      ∀ r,∃ a,sources a r}

noncomputable def markedTowerFiniteReturnedSourceRowsLabels :
    LabelIso (MarkedTowerPhysicalNativeSources frame marks (ret.map frame.owner) outer)
      (MarkedTowerFiniteReturnedSourceRows frame marks ret outer) where
  forward sources q := ⟨fun a r => (sources ⟨(q,r.val),r.property⟩).val a,
    fun r => (sources ⟨(q,r.val),r.property⟩).property⟩
  backward rows arc := ⟨fun a => (rows arc.val.1).val a ⟨arc.val.2,arc.property⟩,
    (rows arc.val.1).property ⟨arc.val.2,arc.property⟩⟩
  left_inverse := by intro sources; funext arc; apply Subtype.ext; rfl
  right_inverse := by intro rows; funext q; apply Subtype.ext; rfl

noncomputable def MarkedTowerFiniteReturnedSourceCoverage
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (rows : MarkedTowerFiniteReturnedSourceRows frame marks ret outer) : Prop :=
  ∀ q fat a,(∃ r,(rows q).val a r) ↔
    markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none

 theorem marked_tower_finite_returned_ENTIRE_literal_source_row
    (sources : MarkedTowerPhysicalNativeSources frame marks (ret.map frame.owner) outer)
    (q : frame.quotient) (a : SelfcoreTowerCell frame.owner q) :
    (∃ arc : SelfcoreTowerArc outer.val,∃ ha : frame.owner a.val=arc.val.1,
      arc.val.2≠q ∧ (sources arc).val ⟨a.val,ha⟩) ↔
      ∃ r,((markedTowerFiniteReturnedSourceRowsLabels frame marks ret outer).forward sources q).val a r := by
  constructor
  · rintro ⟨⟨⟨s,r⟩,edge⟩,ha,_,hit⟩
    have same : s=q := ha.symm.trans a.property
    subst s
    exact ⟨⟨r,edge⟩,hit⟩
  · rintro ⟨r,hit⟩
    exact ⟨⟨(q,r.val),r.property⟩,a.property,
      (fun same => outer.property.loopless q (by change r.val=q at same; exact Eq.mp (congrArg (fun target => outer.val q target) same) r.property)),hit⟩

 theorem marked_tower_finite_returned_ENTIRE_local_compatibility_iff
    (header : C) (root : frame.entry frame.root=header)
    (sources : MarkedTowerPhysicalNativeSources frame marks (ret.map frame.owner) outer)
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) :
    MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret ⟨outer,sources,children⟩ ↔
      MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children ∧
      MarkedTowerFiniteReturnedSourceCoverage fuel vertices frame marks ret outer children
        ((markedTowerFiniteReturnedSourceRowsLabels frame marks ret outer).forward sources) := by
  let decoded := markedTowerFiniteRootDecodedChildren fuel vertices frame marks children
  let actual := markedTowerPhysicalNativeContentsFrame frame marks (ret.map frame.owner) outer
  let code := MarkedTowerPhysicalTreeCode.node actual sources decoded
  have exterior : ∀ q (a : SelfcoreTowerCell frame.owner q),
      (∃ b,¬ (frame.owner b=q) ∧ markedTowerPhysicalTreeRelation code a.val b) ↔
        ∃ r,((markedTowerFiniteReturnedSourceRowsLabels frame marks ret outer).forward sources q).val a r := by
    intro q a
    exact (marked_tower_physical_ENTIRE_exterior_source_columns actual sources decoded q a.val a.property).trans
      (marked_tower_finite_returned_ENTIRE_literal_source_row frame marks ret outer sources q a)
  constructor
  · intro compatible
    refine ⟨⟨compatible.2.1,?_,compatible.2.2.2⟩,?_⟩
    · intro q fat a
      have returned := congrFun (congrFun (compatible.2.2.1 q fat) none) (some a)
      exact Iff.of_eq returned
    · intro q fat a
      have returned := congrFun (congrFun (compatible.2.2.1 q fat) (some a)) none
      exact (exterior q a).symm.trans (Iff.of_eq returned.symm)
  · rintro ⟨⟨body,row,core⟩,coverage⟩
    refine ⟨root,body,?_,core⟩
    intro q fat
    funext a b
    apply propext
    cases a with
    | none =>
      cases b with
      | none => exact ⟨fun edge => False.elim (marked_tower_finite_root_ENTIRE_child_none_loopless fuel vertices frame marks children q fat edge),False.elim⟩
      | some b => exact row q fat b
    | some a =>
      cases b with
      | none => exact (coverage q fat a).symm.trans (exterior q a).symm
      | some b =>
        change markedTowerPhysicalTreeRelation (decoded q fat) (some a) (some b) ↔
          (markedTowerPhysicalTreeInternal actual decoded a.val b.val ∨ _)
        have inside := marked_tower_physical_tree_internal_ALL_cell_edges actual decoded q fat a b
        constructor
        · intro edge; exact Or.inl (inside.mpr edge)
        · rintro (edge | ⟨different,_,_⟩)
          · exact inside.mp edge
          · exact False.elim (different (a.property.trans b.property.symm))

section CountedReturnedSources
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)

abbrev MarkedTowerFiniteReturnedCellSources (q : frame.quotient) :=
  {sources : SelfcoreTowerCell frame.owner q → MarkedTowerFiniteReturnedSourceTargets frame marks ret outer q → Prop //
    (∀ r,∃ a,sources a r) ∧ ∀ fat a,(∃ r,sources a r) ↔
      markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none}

noncomputable def markedTowerFiniteReturnedCellSourcesListing (q : frame.quotient) :
    FiniteListing (MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q) :=
  subtypeListing (generalPiListing (subtypeListing vertices (fun a => frame.owner a=q))
    (fun _ => predicateListing (markedTowerFiniteReturnedSourceTargetsListing frame marks ret outer q).elements
      (markedTowerFiniteReturnedSourceTargetsListing frame marks ret outer q).complete)) _

noncomputable def markedTowerFiniteReturnedCoveredRowsCellLabels :
    LabelIso
      {rows : MarkedTowerFiniteReturnedSourceRows frame marks ret outer //
        MarkedTowerFiniteReturnedSourceCoverage fuel vertices frame marks ret outer children rows}
      (∀ q,MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q) where
  forward rows q := ⟨(rows.val q).val,(rows.val q).property,rows.property q⟩
  backward cells := ⟨fun q => ⟨(cells q).val,(cells q).property.1⟩,fun q => (cells q).property.2⟩
  left_inverse := by intro rows; apply Subtype.ext; funext q; apply Subtype.ext; rfl
  right_inverse := by intro cells; funext q; apply Subtype.ext; rfl



abbrev MarkedTowerFiniteReturnedShooters (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :=
  {a : SelfcoreTowerCell frame.owner q //
    markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none}

abbrev MarkedTowerFiniteReturnedNonReturnTargets (q : frame.quotient) :=
  {r : frame.quotient // ret.map frame.owner≠some r ∧ outer.val q r}

noncomputable def markedTowerFiniteReturnedNonReturnTargetsListing (q : frame.quotient) :=
  subtypeListing frame.vertices (fun r => ret.map frame.owner≠some r ∧ outer.val q r)

abbrev MarkedTowerFiniteReturnedFatSplit (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :=
  {data : (MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat → Prop) ×
      (MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat →
        MarkedTowerFiniteReturnedNonReturnTargets frame marks ret outer q → Prop) //
    ((∃ a,data.1 a) ↔ levelActualReturnShot outer.val (ret.map frame.owner) q=true) ∧
    (∀ r,∃ a,data.2 a r) ∧ ∀ a,¬ data.1 a → ∃ r,data.2 a r}

noncomputable def markedTowerFiniteReturnedFatCellSplitLabels (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    LabelIso (MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q)
      (MarkedTowerFiniteReturnedFatSplit fuel vertices frame marks ret outer children q fat) where
  forward sources := ⟨(fun a => ∃ r : MarkedTowerFiniteReturnedSourceTargets frame marks ret outer q,
      ret.map frame.owner=some r.val ∧ sources.val a.val r,
    fun a r => sources.val a.val ⟨r.val,r.property.2⟩),
    (by
      constructor
      · rintro ⟨a,r,same,hit⟩
        exact (decide_eq_true_eq).mpr ⟨r.val,same,r.property⟩
      · intro shot
        obtain ⟨r,same,arc⟩ := (decide_eq_true_eq).mp shot
        obtain ⟨a,hit⟩ := sources.property.1 ⟨r,arc⟩
        exact ⟨⟨a,(sources.property.2 fat a).mp ⟨⟨r,arc⟩,hit⟩⟩,⟨r,arc⟩,same,hit⟩),
    (by
      intro r
      obtain ⟨a,hit⟩ := sources.property.1 ⟨r.val,r.property.2⟩
      exact ⟨⟨a,(sources.property.2 fat a).mp ⟨⟨r.val,r.property.2⟩,hit⟩⟩,hit⟩),
    (by
      intro a mandatory
      obtain ⟨r,hit⟩ := (sources.property.2 fat a.val).mpr a.property
      exact ⟨⟨r.val,fun same => mandatory ⟨r,same,hit⟩,r.property⟩,hit⟩)⟩
  backward data := ⟨fun a r => ∃ shot,
      (ret.map frame.owner=some r.val ∧ data.val.1 ⟨a,shot⟩) ∨
        ∃ different : ret.map frame.owner≠some r.val,data.val.2 ⟨a,shot⟩ ⟨r.val,different,r.property⟩,
    (by
      intro r
      by_cases returned : ret.map frame.owner=some r.val
      · have shot : levelActualReturnShot outer.val (ret.map frame.owner) q=true :=
          (decide_eq_true_eq).mpr ⟨r.val,returned,r.property⟩
        obtain ⟨a,hit⟩ := data.property.1.mpr shot
        exact ⟨a.val,a.property,Or.inl ⟨returned,hit⟩⟩
      · obtain ⟨a,hit⟩ := data.property.2.1 ⟨r.val,returned,r.property⟩
        exact ⟨a.val,a.property,Or.inr ⟨returned,hit⟩⟩),
    (by
      intro other a
      constructor
      · rintro ⟨r,shot,_⟩
        exact shot
      · intro shot
        by_cases inherited : data.val.1 ⟨a,shot⟩
        · obtain ⟨r,same,arc⟩ := (decide_eq_true_eq).mp (data.property.1.mp ⟨⟨a,shot⟩,inherited⟩)
          exact ⟨⟨r,arc⟩,shot,Or.inl ⟨same,inherited⟩⟩
        · obtain ⟨r,hit⟩ := data.property.2.2 ⟨a,shot⟩ inherited
          exact ⟨⟨r.val,r.property.2⟩,shot,Or.inr ⟨r.property.1,hit⟩⟩)⟩
  left_inverse := by
    intro sources
    apply Subtype.ext
    funext a r
    apply propext
    constructor
    · rintro ⟨shot,(⟨same,s,other,hit⟩ | ⟨different,hit⟩)⟩
      · have target : s=r := Subtype.ext (Option.some.inj (other.symm.trans same))
        exact Eq.mp (congrArg (sources.val a) target) hit
      · exact hit
    · intro hit
      have shot := (sources.property.2 fat a).mp ⟨r,hit⟩
      refine ⟨shot,?_⟩
      by_cases same : ret.map frame.owner=some r.val
      · exact Or.inl ⟨same,r,same,hit⟩
      · exact Or.inr ⟨same,hit⟩
  right_inverse := by
    intro data
    apply Subtype.ext
    apply Prod.ext
    · funext a
      apply propext
      constructor
      · rintro ⟨r,same,shot,(⟨_,hit⟩ | ⟨different,_⟩)⟩
        · exact hit
        · exact False.elim (different same)
      · intro hit
        obtain ⟨r,same,arc⟩ := (decide_eq_true_eq).mp (data.property.1.mp ⟨a,hit⟩)
        exact ⟨⟨r,arc⟩,same,a.property,Or.inl ⟨same,hit⟩⟩
    · funext a r
      apply propext
      constructor
      · rintro ⟨shot,(⟨same,_⟩ | ⟨different,hit⟩)⟩
        · exact False.elim (r.property.1 same)
        · exact hit
      · exact fun hit => ⟨a.property,Or.inr ⟨r.property.1,hit⟩⟩

abbrev MarkedTowerFiniteReturnedCellProfile (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :=
  {inherited : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat → Prop //
    (∃ a,inherited a) ↔ levelActualReturnShot outer.val (ret.map frame.owner) q=true}

noncomputable def markedTowerFiniteReturnedCellProfileListing (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :=
  subtypeListing (predicateListing
    (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat).elements
    (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat).complete)
    (fun inherited => (∃ a,inherited a) ↔ levelActualReturnShot outer.val (ret.map frame.owner) q=true)

noncomputable def markedTowerFiniteReturnedFatProfileLabels (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    LabelIso (MarkedTowerFiniteReturnedFatSplit fuel vertices frame marks ret outer children q fat)
      (Sigma (fun profile : MarkedTowerFiniteReturnedCellProfile fuel vertices frame marks ret outer children q fat =>
        ExitLiftEdges (MarkedTowerFiniteReturnedNonReturnTargets frame marks ret outer q)
          (MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat) (fun a => ¬ profile.val a))) where
  forward data := ⟨⟨data.val.1,data.property.1⟩,⟨data.val.2,data.property.2⟩⟩
  backward data := ⟨(data.fst.val,data.snd.val),data.fst.property,data.snd.property⟩
  left_inverse := by intro data; apply Subtype.ext; rfl
  right_inverse := by rintro ⟨⟨profile,presence⟩,⟨edges,covered,mandatory⟩⟩; rfl

noncomputable def markedTowerFiniteReturnedFatCellProfileLabels (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :=
  (markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat).trans
    (markedTowerFiniteReturnedFatProfileLabels fuel vertices frame marks ret outer children q fat)

noncomputable def markedTowerFiniteReturnedFatProfilesListing (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :=
  sigmaListing (markedTowerFiniteReturnedCellProfileListing fuel vertices frame marks ret outer children q fat)
    (fun profile => exitLiftEdgesListing (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
      (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) (fun a => ¬ profile.val a))

noncomputable def markedTowerFiniteReturnedCellProfileScalar
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q)
    (profile : MarkedTowerFiniteReturnedCellProfile fuel vertices frame marks ret outer children q fat) : Int :=
  standaloneSelfcoreLift (levelActualNonReturnDegree frame.vertices outer.val (ret.map frame.owner) q)
    (subtypeListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) profile.val).elements.length
    (subtypeListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) (fun a => ¬ profile.val a)).elements.length

 theorem marked_tower_finite_returned_ENTIRE_profile_scalar_lift
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q)
    (profile : MarkedTowerFiniteReturnedCellProfile fuel vertices frame marks ret outer children q fat) :
    (finiteCardinality ⟨exitLiftEdgesListing (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
      (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) (fun a => ¬ profile.val a)⟩ : Int)=
      markedTowerFiniteReturnedCellProfileScalar fuel vertices frame marks ret outer children q fat profile := by
  have degree : (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q).elements.length=
      levelActualNonReturnDegree frame.vertices outer.val (ret.map frame.owner) q := by
    rw [markedTowerFiniteReturnedNonReturnTargetsListing,selection_size_listing]
    rfl
  have scalar := tower_exit_placement_scalar_formula (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
    (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) profile.val
  rw [degree] at scalar
  exact scalar

noncomputable def markedTowerFiniteReturnedFatCellScalarSum (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) : Int :=
  ((markedTowerFiniteReturnedCellProfileListing fuel vertices frame marks ret outer children q fat).elements.map
    (markedTowerFiniteReturnedCellProfileScalar fuel vertices frame marks ret outer children q fat)).sum

 theorem marked_tower_finite_returned_ENTIRE_fat_cell_profile_scalar_count
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    (finiteCardinality ⟨markedTowerFiniteReturnedCellSourcesListing fuel vertices frame marks ret outer children q⟩ : Int)=
      markedTowerFiniteReturnedFatCellScalarSum fuel vertices frame marks ret outer children q fat := by
  let labels := markedTowerFiniteReturnedFatCellProfileLabels fuel vertices frame marks ret outer children q fat
  let profiles := markedTowerFiniteReturnedCellProfileListing fuel vertices frame marks ret outer children q fat
  let target := markedTowerFiniteReturnedFatProfilesListing fuel vertices frame marks ret outer children q fat
  have counted := cardinality_bijection
    ⟨markedTowerFiniteReturnedCellSourcesListing fuel vertices frame marks ret outer children q⟩ ⟨target⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have fibers := cardinality_sigma profiles (fun profile => ⟨exitLiftEdgesListing
    (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
    (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) (fun a => ¬ profile.val a)⟩) ⟨target⟩
  rw [counted,fibers,← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact marked_tower_finite_returned_ENTIRE_profile_scalar_lift fuel vertices frame marks ret outer children q fat profile

 theorem marked_tower_finite_returned_ENTIRE_literal_inherited_profile
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q)
    (sources : MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q)
    (a : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat) :
    ((markedTowerFiniteReturnedFatCellProfileLabels fuel vertices frame marks ret outer children q fat).forward sources).fst.val a ↔
      ∃ r : MarkedTowerFiniteReturnedSourceTargets frame marks ret outer q,
        ret.map frame.owner=some r.val ∧ sources.val a.val r := Iff.rfl

noncomputable def markedTowerFiniteReturnedSingletonCellSources (q : frame.quotient) (thin : ¬ MarkedTowerPhysicalCellFat frame q) :
    MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q :=
  ⟨fun _ _ => True,fun _ => ⟨⟨frame.entry q,frame.entryIn q⟩,trivial⟩,fun fat => False.elim (thin fat)⟩

theorem marked_tower_finite_returned_ENTIRE_singleton_cell_source_unique (q : frame.quotient) (thin : ¬ MarkedTowerPhysicalCellFat frame q)
    (sources : MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q) :
    sources=markedTowerFiniteReturnedSingletonCellSources fuel vertices frame marks ret outer children q thin := by
  apply Subtype.ext
  funext a r
  apply propext
  constructor
  · intro _; trivial
  · intro _
    obtain ⟨b,edge⟩ := sources.property.1 r
    have same : b=a := by
      apply Subtype.ext
      apply Classical.byContradiction
      intro different
      exact thin ⟨b.val,a.val,b.property,a.property,different⟩
    exact Eq.mp (congrArg (fun v => sources.val v r) same) edge

theorem marked_tower_finite_returned_ENTIRE_singleton_cell_source_count (q : frame.quotient) (thin : ¬ MarkedTowerPhysicalCellFat frame q) :
    finiteCardinality ⟨markedTowerFiniteReturnedCellSourcesListing fuel vertices frame marks ret outer children q⟩=1 := by
  have counted := cardinality_bijection
    ⟨markedTowerFiniteReturnedCellSourcesListing fuel vertices frame marks ret outer children q⟩ ⟨unitListing⟩
    (fun _ => ()) (fun _ => markedTowerFiniteReturnedSingletonCellSources fuel vertices frame marks ret outer children q thin)
    (fun sources => (marked_tower_finite_returned_ENTIRE_singleton_cell_source_unique fuel vertices frame marks ret outer children q thin sources).symm)
    (fun _ => rfl)
  exact counted.trans (cardinality_from_listing ⟨unitListing⟩ unitListing)


noncomputable def markedTowerFiniteReturnedCellScalarSum (q : frame.quotient) : Int :=
  if fat : MarkedTowerPhysicalCellFat frame q then
    markedTowerFiniteReturnedFatCellScalarSum fuel vertices frame marks ret outer children q fat else 1

theorem marked_tower_finite_returned_ENTIRE_ALL_cell_profile_scalar_count (q : frame.quotient) :
    (finiteCardinality ⟨markedTowerFiniteReturnedCellSourcesListing fuel vertices frame marks ret outer children q⟩ : Int)=
      markedTowerFiniteReturnedCellScalarSum fuel vertices frame marks ret outer children q := by
  unfold markedTowerFiniteReturnedCellScalarSum
  split
  · rename_i fat
    exact marked_tower_finite_returned_ENTIRE_fat_cell_profile_scalar_count fuel vertices frame marks ret outer children q fat
  · rename_i thin
    rw [marked_tower_finite_returned_ENTIRE_singleton_cell_source_count fuel vertices frame marks ret outer children q thin]
    rfl

noncomputable def markedTowerFiniteReturnedCoveredCellProductListing :=
  generalPiListing frame.vertices (markedTowerFiniteReturnedCellSourcesListing fuel vertices frame marks ret outer children)

theorem marked_tower_finite_returned_ENTIRE_ALL_source_profile_scalar_product :
    (finiteCardinality ⟨markedTowerFiniteReturnedCoveredCellProductListing fuel vertices frame marks ret outer children⟩ : Int)=
      (frame.vertices.elements.map (markedTowerFiniteReturnedCellScalarSum fuel vertices frame marks ret outer children)).prod := by
  rw [cardinality_pi_general frame.vertices
    (fun q => ⟨markedTowerFiniteReturnedCellSourcesListing fuel vertices frame marks ret outer children q⟩),← product_map_nat_cast]
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  exact marked_tower_finite_returned_ENTIRE_ALL_cell_profile_scalar_count fuel vertices frame marks ret outer children q


noncomputable def markedTowerFiniteReturnedInheritedPhysicalProfile
    (q : frame.quotient) (sources : MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q)
    (a : SelfcoreTowerCell frame.owner q) : Prop :=
  ∃ r : MarkedTowerFiniteReturnedSourceTargets frame marks ret outer q,
    ret.map frame.owner=some r.val ∧ sources.val a r

theorem marked_tower_finite_returned_ENTIRE_profile_physical_populations
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q)
    (sources : MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q) :
    let profile := ((markedTowerFiniteReturnedFatCellProfileLabels fuel vertices frame marks ret outer children q fat).forward sources).fst
    let inherited := markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices frame marks ret outer children q sources
    (subtypeListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) profile.val).elements.length=
      selectionSize (subtypeListing vertices (fun a => frame.owner a=q)).elements inherited ∧
    (subtypeListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) (fun a => ¬ profile.val a)).elements.length=
      selectionSize (subtypeListing vertices (fun a => frame.owner a=q)).elements
        (fun a => markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none ∧ ¬ inherited a) := by
  dsimp only
  let cells := subtypeListing vertices (fun a => frame.owner a=q)
  let shot := fun a : SelfcoreTowerCell frame.owner q =>
    markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none
  let inherited := markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices frame marks ret outer children q sources
  have contained : ∀ a,inherited a → shot a := by
    intro a hit
    obtain ⟨r,_,edge⟩ := hit
    exact (sources.property.2 fat a).mp ⟨r,edge⟩
  constructor
  · rw [selection_size_listing]
    exact contained_selection_size cells contained
  · rw [selection_size_listing]
    have counted := contained_selection_size cells (S:=shot) (P:=fun a => shot a ∧ ¬ inherited a) (fun _ h => h.1)
    refine Eq.trans ?_ counted
    apply congrArg (selectionSize (subtypeListing cells shot).elements)
    funext a
    exact propext ⟨fun h => ⟨a.property,h⟩,fun h => h.2⟩

end CountedReturnedSources
section WholeReturnedProfileCensus
variable (header : C) (root : frame.entry frame.root=header)

abbrev MarkedTowerFiniteReturnedLiftContents :=
  Sigma (fun outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) =>
    Sigma (fun children : {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks //
        MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children} =>
      ∀ q,MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children.val q))

noncomputable def markedTowerFiniteReturnedLiftContentsLabels :
    LabelIso
      {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
        MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node}
      (MarkedTowerFiniteReturnedLiftContents fuel vertices frame marks ret) where
  forward node :=
    let spec := (marked_tower_finite_returned_ENTIRE_local_compatibility_iff fuel vertices frame marks ret node.val.fst header root
      node.val.snd.1 node.val.snd.2).mp node.property
    ⟨node.val.fst,⟨node.val.snd.2,spec.1⟩,
      (markedTowerFiniteReturnedCoveredRowsCellLabels fuel vertices frame marks ret node.val.fst node.val.snd.2).forward
        ⟨(markedTowerFiniteReturnedSourceRowsLabels frame marks ret node.val.fst).forward node.val.snd.1,spec.2⟩⟩
  backward contents := by
    let covered := (markedTowerFiniteReturnedCoveredRowsCellLabels fuel vertices frame marks ret contents.fst contents.snd.fst.val).backward contents.snd.snd
    let sources := (markedTowerFiniteReturnedSourceRowsLabels frame marks ret contents.fst).backward covered.val
    refine ⟨⟨contents.fst,sources,contents.snd.fst.val⟩,?_⟩
    apply (marked_tower_finite_returned_ENTIRE_local_compatibility_iff fuel vertices frame marks ret contents.fst header root sources contents.snd.fst.val).mpr
    refine ⟨contents.snd.fst.property,?_⟩
    change MarkedTowerFiniteReturnedSourceCoverage fuel vertices frame marks ret contents.fst contents.snd.fst.val
      ((markedTowerFiniteReturnedSourceRowsLabels frame marks ret contents.fst).forward
        ((markedTowerFiniteReturnedSourceRowsLabels frame marks ret contents.fst).backward covered.val))
    rw [(markedTowerFiniteReturnedSourceRowsLabels frame marks ret contents.fst).right_inverse]
    exact covered.property
  left_inverse := by
    rintro ⟨⟨outer,sources,children⟩,compatible⟩
    apply Subtype.ext
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
    let spec := (marked_tower_finite_returned_ENTIRE_local_compatibility_iff fuel vertices frame marks ret outer header root sources children).mp compatible
    let covered := (⟨(markedTowerFiniteReturnedSourceRowsLabels frame marks ret outer).forward sources,spec.2⟩ :
      {rows : MarkedTowerFiniteReturnedSourceRows frame marks ret outer // MarkedTowerFiniteReturnedSourceCoverage fuel vertices frame marks ret outer children rows})
    change (markedTowerFiniteReturnedSourceRowsLabels frame marks ret outer).backward
      (((markedTowerFiniteReturnedCoveredRowsCellLabels fuel vertices frame marks ret outer children).backward
        ((markedTowerFiniteReturnedCoveredRowsCellLabels fuel vertices frame marks ret outer children).forward covered)).val)=sources
    rw [(markedTowerFiniteReturnedCoveredRowsCellLabels fuel vertices frame marks ret outer children).left_inverse]
    exact (markedTowerFiniteReturnedSourceRowsLabels frame marks ret outer).left_inverse sources
  right_inverse := by
    rintro ⟨outer,children,cells⟩
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl ?_))
    apply heq_of_eq
    let covered := (markedTowerFiniteReturnedCoveredRowsCellLabels fuel vertices frame marks ret outer children.val).backward cells
    change (markedTowerFiniteReturnedCoveredRowsCellLabels fuel vertices frame marks ret outer children.val).forward
      ⟨(markedTowerFiniteReturnedSourceRowsLabels frame marks ret outer).forward
        ((markedTowerFiniteReturnedSourceRowsLabels frame marks ret outer).backward covered.val),_⟩=cells
    have same := (markedTowerFiniteReturnedSourceRowsLabels frame marks ret outer).right_inverse covered.val
    refine Eq.trans ?_ ((markedTowerFiniteReturnedCoveredRowsCellLabels fuel vertices frame marks ret outer children.val).right_inverse cells)
    apply congrArg (markedTowerFiniteReturnedCoveredRowsCellLabels fuel vertices frame marks ret outer children.val).forward
    exact Subtype.ext same

variable (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)

noncomputable def markedTowerFiniteReturnedNativeOuterFULLKeyListing :=
  tagFiberListing (levelMarkedFlatGraphListing frame.vertices frame.root
    (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q) (ret.map frame.owner))
    (fun outer => levelActualNamedChildInputKey frame.vertices indexing outer) key

abbrev MarkedTowerFiniteReturnedFULLKeyLiftContents :=
  Sigma (fun outer : {outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) //
      levelActualNamedChildInputKey frame.vertices indexing outer=key} =>
    Sigma (fun children : {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks //
        MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children} =>
      ∀ q,MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer.val children.val q))

noncomputable def markedTowerFiniteReturnedFULLKeyLiftContentsLabels :
    LabelIso
      {node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
          MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node} //
        levelActualNamedChildInputKey frame.vertices indexing node.val.fst=key}
      (MarkedTowerFiniteReturnedFULLKeyLiftContents fuel vertices frame marks ret indexing key) := by
  let first := markedSubtypeLabels (markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root)
    (fun node => levelActualNamedChildInputKey frame.vertices indexing node.val.fst=key)
    (fun contents => levelActualNamedChildInputKey frame.vertices indexing contents.fst=key) (fun _ => Iff.rfl)
  let second : LabelIso
      {contents : MarkedTowerFiniteReturnedLiftContents fuel vertices frame marks ret //
        levelActualNamedChildInputKey frame.vertices indexing contents.fst=key}
      (MarkedTowerFiniteReturnedFULLKeyLiftContents fuel vertices frame marks ret indexing key) := {
    forward contents := ⟨⟨contents.val.fst,contents.property⟩,contents.val.snd⟩
    backward contents := ⟨⟨contents.fst.val,contents.snd⟩,contents.fst.property⟩
    left_inverse := by rintro ⟨⟨outer,children,cells⟩,same⟩; rfl
    right_inverse := by rintro ⟨⟨outer,same⟩,children,cells⟩; rfl }
  exact first.trans second

noncomputable def markedTowerFiniteReturnedFULLKeyLiftContentsListing :
    FiniteListing (MarkedTowerFiniteReturnedFULLKeyLiftContents fuel vertices frame marks ret indexing key) :=
  sigmaListing (markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key) (fun outer =>
    sigmaListing (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks) (fun children =>
      markedTowerFiniteReturnedCoveredCellProductListing fuel vertices frame marks ret outer.val children.val))

end WholeReturnedProfileCensus
end FiniteReturnedSourceFibers
end ReducibleFlow.Formal
