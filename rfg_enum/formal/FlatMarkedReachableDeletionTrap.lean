module
public import FlatMarkedReturnLocationObstructions
public import FlatMarkedLastConeUpstreamPropagation

@[expose] public section

/-! A concrete only-return predecessor reached from the current mark cannot
acquire escape arcs in any upstream shell. This propagates the actual portal
obstruction, rather than assuming that child deletion strongness is inherited. -/
namespace ReducibleFlow.Formal
universe u

def FlatMarkedReachableDeletionTrap {V : Type u} (E : V → V → Prop) (entry mark r : V) : Prop :=
  ∃ a, a ≠ entry ∧ a ≠ r ∧ E a r ∧ (∀ b, E a b → b = r) ∧
    Reach (deleteVertex E entry) mark a

theorem flat_marked_reachable_deletion_trap_not_Strong
    {V : Type u} {E : V → V → Prop} {entry mark r : V}
    (trap : FlatMarkedReachableDeletionTrap E entry mark r) (different : entry ≠ r) :
    ¬ Strong (inducedRelation E (fun v => v ≠ r)) := by
  rintro strong
  obtain ⟨a,away,notReturn,edge,only,reached⟩ := trap
  let point : {v : V // v ≠ r} := ⟨a,notReturn⟩
  let root : {v : V // v ≠ r} := ⟨entry,different⟩
  have sink : Sink (inducedRelation E (fun v => v ≠ r)) point :=
    fun b incoming => b.property (only b.val incoming)
  have same := congrArg Subtype.val (reach_from_sink_eq sink (strong point root))
  exact away same.symm

theorem flat_marked_reachable_deletion_trap_graph_iso
    {V W : Type u} {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (entry mark r : V)
    (trap : FlatMarkedReachableDeletionTrap E entry mark r) :
    FlatMarkedReachableDeletionTrap F (iso.forward entry) (iso.forward mark) (iso.forward r) := by
  obtain ⟨a,away,notReturn,edge,only,reached⟩ := trap
  refine ⟨iso.forward a,fun same => away (iso_injective iso same),
    fun same => notReturn (iso_injective iso same),(iso.edge_iff a r).mp edge,?_,
    (iso_reach_iff (iso.deleted entry)).mp reached⟩
  intro b incoming
  have back : E a (iso.backward b) := (iso.edge_iff a (iso.backward b)).mpr (by
    rw [iso.right_inverse]; exact incoming)
  have same := congrArg iso.forward (only _ back)
  rw [iso.right_inverse] at same
  exact same

theorem flat_marked_shell_next_focus_reachable_deletion_trap
    {C L P : Type u} (cones : FiniteListing C) {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) :
    FlatMarkedReachableDeletionTrap (flatMarkedShellRelation data)
      (.inr (.inr entry)) (.inl portal) (.inr (.inr focus)) := by
  obtain ⟨a,sink,reached⟩ := dag_reaches_sink cones data.cone.fst.val.property portal
  refine ⟨.inl a,(by intro same; cases same),(by intro same; cases same),
    ⟨rfl,data.cone.snd.property a sink⟩,?_,flat_marked_shell_portal_reaches_cone cones data a⟩
  intro b edge
  rcases b with c | (l | p)
  · exact False.elim (sink c edge)
  · exact False.elim edge
  · exact congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) edge.1

theorem flat_marked_upstream_shell_reachable_deletion_trap
    {C L P : Type u} (cones : FiniteListing C) {portal : C} {entry focus r : P}
    (data : FlatMarkedShellData C L P portal entry focus)
    (trap : FlatMarkedReachableDeletionTrap data.core.val entry focus r) :
    FlatMarkedReachableDeletionTrap (flatMarkedShellRelation data)
      (.inr (.inr entry)) (.inl portal) (.inr (.inr r)) := by
  obtain ⟨a,away,notReturn,edge,only,reached⟩ := trap
  have noPortal : ¬ data.portalHits a := by
    intro hit
    exact (data.portalSupported a hit).elim away (fun absent => absent reached)
  have noLimbo : ∀ l, ¬ data.limbo.snd.snd.val a l := by
    intro l hit
    exact (data.limboSupported a l hit).elim away (fun absent => absent reached)
  refine ⟨.inr (.inr a),fun same => away (Sum.inr.inj (Sum.inr.inj same)),
    fun same => notReturn (Sum.inr.inj (Sum.inr.inj same)),edge,
    ?_,(flat_marked_shell_portal_core_reach_iff cones data a away).mpr reached⟩
  intro b incoming
  rcases b with c | (l | p)
  · exact False.elim (noPortal incoming.2)
  · exact False.elim (noLimbo l incoming)
  · exact congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) (only p incoming)

end ReducibleFlow.Formal

