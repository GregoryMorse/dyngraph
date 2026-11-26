module
public import SelfcoreChainFlatAssembly
public import RegionCounting

@[expose] public section

/-! Independent return graphs and covered physical source subsets construct
actual inflation data. Local body HU is derived from return-root validity. -/
namespace ReducibleFlow.Formal
universe u v
variable {V : Type u} {Q : Type v}

structure SelfcoreTowerReturnGraph (C : Type u) (root : C) where
  graph : StrongRootedGraph (Option C) (some root)
  bodyStrong : Strong (fun a b => graph.val (some a) (some b))
  returnRow : ∀ a, graph.val none (some a) ↔ a=root

public theorem returnBodyHU {C : Type u} (E : Option C → Option C → Prop) (root : C)
    (valid : HUreducible E (some root)) : HUreducible (fun a b => E (some a) (some b)) root := by
  obtain ⟨F,subset,acyclic,back⟩ := valid
  refine ⟨fun a b => F (some a) (some b),(fun a b edge => subset _ _ edge),?_,?_⟩
  · intro a b edge path
    exact acyclic _ _ edge (reach_map some (fun _ _ e => e) path)
  · intro a b edge omitted
    rcases back (some a) (some b) edge omitted with sameRoot | sameTarget | impossible
    · exact Or.inl (Option.some.inj sameRoot)
    · exact Or.inr (Or.inl (Option.some.inj sameTarget))
    · exact Or.inr (Or.inr (fun path => impossible (reach_map some
        (fun x y e => ⟨fun equal => e.1 (Option.some.inj equal),fun equal => e.2.1 (Option.some.inj equal),e.2.2⟩) path)))

noncomputable def selfcoreTowerReturnBodyGraph {C : Type u} {root : C} (vertices : FiniteListing C)
    (returned : SelfcoreTowerReturnGraph C root) : StrongRootedGraph C root :=
  ⟨(fun a b => returned.graph.val (some a) (some b)),returned.bodyStrong,
    (fun a => returned.graph.property.2.1 (some a)),
    (finite_collapse_iff_hu vertices.elements vertices.complete (returned.bodyStrong root)).mpr
      (by exact returnBodyHU returned.graph.val root (collapse_hu returned.graph.property.2.2))⟩

abbrev SelfcoreTowerCell (label : V → Q) (q : Q) := {a : V // label a=q}
abbrev SelfcoreTowerArc (outer : Q → Q → Prop) := {pair : Q × Q // outer pair.1 pair.2}

structure SelfcoreTowerReturnChoices (outer : Q → Q → Prop) (label : V → Q) (entry : Q → V)
    (entryIn : ∀ q,label (entry q)=q) where
  returns : ∀ q, SelfcoreTowerReturnGraph (SelfcoreTowerCell label q) ⟨entry q,entryIn q⟩
  sources : ∀ arc : SelfcoreTowerArc outer, {selected : SelfcoreTowerCell label arc.val.1 → Prop // ∃ a,selected a}

noncomputable def selfcoreTowerReturnInternal {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} (choices : SelfcoreTowerReturnChoices outer label entry entryIn) (a b : V) : Prop :=
  ∃ q, ∃ first : label a=q, ∃ second : label b=q,
    (choices.returns q).graph.val (some ⟨a,first⟩) (some ⟨b,second⟩)

noncomputable def selfcoreTowerReturnOutgoing {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} (choices : SelfcoreTowerReturnChoices outer label entry entryIn) (a : V) (q : Q) : Prop :=
  ∃ arc : SelfcoreTowerArc outer, ∃ first : label a=arc.val.1, arc.val.2=q ∧ (choices.sources arc).val ⟨a,first⟩

theorem selfcore_tower_return_internal_physical_cell_iff {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} (choices : SelfcoreTowerReturnChoices outer label entry entryIn)
    (q : Q) (a b : SelfcoreTowerCell label q) :
    selfcoreTowerReturnInternal choices a.val b.val ↔ (choices.returns q).graph.val (some a) (some b) := by
  constructor
  · rintro ⟨r,first,second,edge⟩
    have same : r=q := first.symm.trans a.property
    cases same
    exact edge
  · intro edge
    exact ⟨q,a.property,b.property,edge⟩

noncomputable def selfcoreTowerReturnChoicesToInflationData {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q)
    (choices : SelfcoreTowerReturnChoices outer label entry entryIn) : SingleEntryInflationData outer label entry where
  internal := selfcoreTowerReturnInternal choices
  internal_supported := by rintro a b ⟨q,first,second,_⟩; exact first.trans second.symm
  internal_loopless := by
    rintro a ⟨q,first,second,edge⟩
    exact (choices.returns q).graph.property.2.1 (some ⟨a,first⟩) edge
  internal_strong := by
    intro a b same
    have path := (choices.returns (label a)).bodyStrong ⟨a,rfl⟩ ⟨b,same.symm⟩
    apply reach_map Subtype.val ?_ path
    intro x y edge
    exact ⟨x.property,y.property,label a,x.property,y.property,edge⟩
  internal_hu := by
    intro q
    let body := selfcoreTowerReturnBodyGraph (subtypeListing vertices (fun a => label a=q)) (choices.returns q)
    have relationEq : inducedRelation (selfcoreTowerReturnInternal choices) (fun a => label a=q)=body.val := by
      funext a b
      apply propext
      exact selfcore_tower_return_internal_physical_cell_iff choices q a b
    apply hu_from_induced ⟨entry q,entryIn q⟩
    rw [relationEq]
    exact collapse_hu body.property.2.2
  outgoing := selfcoreTowerReturnOutgoing choices
  outgoing_supported := by
    rintro a q ⟨arc,first,second,_⟩
    exact first.symm ▸ second ▸ arc.property
  outgoing_covered := by
    intro q r edge
    let arc : SelfcoreTowerArc outer := ⟨(q,r),edge⟩
    obtain ⟨a,selected⟩ := (choices.sources arc).property
    exact ⟨a.val,a.property,arc,a.property,rfl,selected⟩

theorem selfcore_tower_independent_assembled_return_graph_exact
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q) (loopless : Loopless outer)
    (choices : SelfcoreTowerReturnChoices outer label entry entryIn)
    (eligible : ∀ q, ∀ a : SelfcoreTowerCell label q,
      (∃ r,selfcoreTowerReturnOutgoing choices a.val r) ↔ (choices.returns q).graph.val (some a) none)
    (q : Q) :
    returnRelation (singleEntryInflationRelation (selfcoreTowerReturnChoicesToInflationData vertices entryIn choices))
      (fun a => label a=q) ⟨entry q,entryIn q⟩=(choices.returns q).graph.val := by
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn choices
  funext a b
  apply propext
  cases a with
  | none =>
    cases b with
    | none =>
      constructor
      · intro impossible; cases impossible
      · intro edge; exact (choices.returns q).graph.property.2.1 none edge
    | some b => exact (choices.returns q).returnRow b |>.symm
  | some a =>
    cases b with
    | some b =>
      constructor
      · intro edge
        have inner := (single_entry_inflation_internal_iff data a.val b.val).mp ⟨edge,a.property.trans b.property.symm⟩
        exact (selfcore_tower_return_internal_physical_cell_iff choices q a b).mp inner
      · intro edge
        exact Or.inl ((selfcore_tower_return_internal_physical_cell_iff choices q a b).mpr edge)
    | none =>
      change (∃ b,¬(label b=q) ∧ singleEntryInflationRelation data a.val b) ↔ _
      constructor
      · rintro ⟨b,outside,edge⟩
        apply (eligible q a).mp
        rcases edge with inner | crossed
        · exact False.elim (outside ((data.internal_supported a.val b inner).symm.trans a.property))
        · exact ⟨label b,crossed.2.2⟩
      · intro returned
        obtain ⟨r,shot⟩ := (eligible q a).mpr returned
        have arc : outer q r := a.property ▸ data.outgoing_supported a.val r shot
        have different : q≠r := by intro same; subst r; exact loopless q arc
        refine ⟨entry r,?_,Or.inr ⟨?_,congrArg entry (entryIn r).symm,?_⟩⟩
        · exact fun same => different ((entryIn r).symm.trans same).symm
        · exact fun same => different (a.property.symm.trans (same.trans (entryIn r)))
        · change selfcoreTowerReturnOutgoing choices a.val (label (entry r))
          rw [entryIn r]
          exact shot

theorem selfcore_tower_independent_physical_mark_validity_iff
    {label : V → Q} {entry : Q → V} (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q)
    (root : Q) (outerVertices : FiniteListing Q) (outer : FlatStrongGraph Q root) (singleton : ∀ a,label a=root → a=entry root)
    (choices : SelfcoreTowerReturnChoices outer.val label entry entryIn)
    (eligible : ∀ q, ∀ a : SelfcoreTowerCell label q,
      (∃ r,selfcoreTowerReturnOutgoing choices a.val r) ↔ (choices.returns q).graph.val (some a) none)
    (q : Q) (different : q≠root) (m : SelfcoreTowerCell label q) :
    T1T2Collapse (singleEntryInflationRelation (selfcoreTowerReturnChoicesToInflationData vertices entryIn choices)) m.val ↔
      T1T2Collapse outer.val q ∧ T1T2Collapse (choices.returns q).graph.val (some m) := by
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn choices
  let E := singleEntryInflationRelation data
  let S := fun a => label a=q
  let b : {a // S a} := ⟨entry q,entryIn q⟩
  have strong : Strong E := single_entry_inflation_strong data entryIn outer.property.2.2 outer.property.1
  have rootValid : T1T2Collapse E (entry root) :=
    (single_entry_inflation_fat_entry_root_validity_iff data vertices entryIn outer.property.2.2 outer.property.1 root).mpr
      (flat_root_reducible outerVertices.elements outerVertices.complete (outer.property.1 root) outer.property.2.1)
  have ports : ∀ a d,¬ S a → S d → E a d → d=b.val := by
    intro a d outside inside edge
    exact (single_entry_inflation_common_entry data a d (fun same => outside (same.trans inside)) edge).trans (congrArg entry inside)
  have bodyStrong : ∀ a d,S a → S d → Reach (inside E S) a d := by
    intro a d ha hd
    apply reach_mono (h := single_entry_inflation_strong_fibers data a d (ha.trans hd.symm))
    intro x y edge
    exact ⟨edge.1.trans ha,edge.2.1.trans ha,edge.2.2⟩
  have outside : ¬ S (entry root) := by
    intro same
    exact different ((entryIn root).symm.trans same).symm
  have scc : DeletedSCC E (entry root) (entry q)=S := by
    funext a
    apply propext
    rw [single_entry_inflation_flat_level_deleted_scc_exact data entryIn root singleton outer.property.2.1]
    constructor
    · intro member
      exact (entryIn q).symm.trans member.2 |>.symm
    · intro member
      refine ⟨?_,(entryIn q).trans member.symm⟩
      intro same
      exact outside (same ▸ member)
  have escape : ∀ u v,S u → ¬ S v → E u v → ∀ xs,Path E v xs b.val → entry root∈xs++[b.val] := by
    intro u v hu hv edge xs path
    have actualPorts : ∀ a d,¬ DeletedSCC E (entry root) (entry q) a →
        DeletedSCC E (entry root) (entry q) d → E a d → d=b.val := by simpa only [scc] using ports
    have actualB : DeletedSCC E (entry root) (entry q) b.val := by rw [scc]; exact b.property
    have actualU : DeletedSCC E (entry root) (entry q) u := by rw [scc]; exact hu
    have actualV : ¬ DeletedSCC E (entry root) (entry q) v := by rw [scc]; exact hv
    exact (top_block_escape actualPorts actualB actualU actualV edge path).2
  have peeled := peel_reducible_iff (b := b) (x := m) vertices.elements vertices.complete ports strong bodyStrong outside escape
  have returned := selfcore_tower_independent_assembled_return_graph_exact vertices entryIn outer.property.2.2 choices eligible q
  rw [returned] at peeled
  have quotientRoot := common_entry_header_quotient_iff vertices b (entry root) ports strong bodyStrong outside rootValid
  have entryLevel := single_entry_inflation_fat_entry_root_validity_iff data vertices entryIn outer.property.2.2 outer.property.1 q
  exact peeled.trans (and_congr (quotientRoot.symm.trans entryLevel) Iff.rfl)

end ReducibleFlow.Formal

