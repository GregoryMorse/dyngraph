module
public import Init.Data.Rat.Lemmas
public import Init.Data.List.Sort.Basic
public import ChallengePart02
import all ChallengePart02

@[expose] public section
noncomputable section
set_option maxErrors 1000
namespace ReducibleFlow.Formal
section PublicationInitialUniverses
universe u w
variable {V : Type u}
variable {V : Type u}
universe v
variable {Q : Type v}
variable {W : Type w}

/-! The two protected-root mass family and explicit fixed-root block kernels. -/
open Classical
variable {W : Type w}

/-! Principal Towers claims with all mathematical inputs exposed. -/
section PublicationFinalTowers
set_option autoImplicit false
universe p z q c d e f r s t
open Classical
section
variable {C : Type u}
def MarkedTowerFiniteEntryOwner (C : Type u) :=
  {owner : C → C // ∀ a,owner (owner a)=owner a}
end
section
variable {C : Type u}
abbrev MarkedTowerFiniteEntrySlot (owner : MarkedTowerFiniteEntryOwner C) :=
  {a : C // owner.val a=a}
end
section
variable {C : Type u}
abbrev MarkedTowerFiniteEntryLevel (C : Type u) :=
  Sigma (fun owner : MarkedTowerFiniteEntryOwner C =>
    Sigma (fun root : MarkedTowerFiniteEntrySlot owner =>
      {outer : StrongRootedGraph (MarkedTowerFiniteEntrySlot owner) root //
        Acyclic (deleteVertex outer.val root) ∧ ∀ a,owner.val a=root.val → a=root.val}))
end
section

structure MarkedTowerPhysicalLevelFrame (C : Type u) where
  quotient : Type u
  vertices : FiniteListing quotient
  root : quotient
  owner : C → quotient
  entry : quotient → C
  entryIn : ∀ q,owner (entry q)=q
  outer : StrongRootedGraph quotient root
  flat : Acyclic (deleteVertex outer.val root)
  singletonRoot : ∀ a,owner a=root → a=entry root
end
section

def MarkedTowerPhysicalCellFat {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
    (q : frame.quotient) : Prop :=
  ∃ a b,frame.owner a=q ∧ frame.owner b=q ∧ a≠b
end
section
variable {C : Type u}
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
end
section
variable {C : Type u}
noncomputable def MarkedTowerFinitePhysicalCodes : Nat → {C : Type u} → FiniteListing C → Type u
  | 0,_,_ => PEmpty
  | fuel+1,D,vertices => Sigma (fun level : MarkedTowerFiniteEntryLevel D =>
      let frame := markedTowerFiniteEntryLevelFrame vertices level
      (∀ arc : SelfcoreTowerArc frame.outer.val,
        {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a}) ×
      (∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
        MarkedTowerFinitePhysicalCodes fuel (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))))
end
section

inductive MarkedTowerPhysicalTreeCode : Type u → Type (u+1) where
  | node {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
      (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
        {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
      (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
        MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q))) :
      MarkedTowerPhysicalTreeCode C
end
section

noncomputable def markedTowerPhysicalTreeRelation {C : Type u} :
    MarkedTowerPhysicalTreeCode C → C → C → Prop
  | .node frame sources children => fun a b =>
    (∃ q,∃ ha : frame.owner a=q,∃ hb : frame.owner b=q,∃ fat : MarkedTowerPhysicalCellFat frame q,
      markedTowerPhysicalTreeRelation (children q fat) (some ⟨a,ha⟩) (some ⟨b,hb⟩)) ∨
    (frame.owner a≠frame.owner b ∧ b=frame.entry (frame.owner b) ∧
      ∃ arc : SelfcoreTowerArc frame.outer.val,∃ ha : frame.owner a=arc.val.1,
        arc.val.2=frame.owner b ∧ (sources arc).val ⟨a,ha⟩)
end
section

def MarkedTowerPhysicalTreeBodyAdmissible {C : Type u} : MarkedTowerPhysicalTreeCode C → Prop
  | .node frame sources children => ∀ q fat,
    (Strong (fun a b : SelfcoreTowerCell frame.owner q =>
      markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ∧
    Loopless (fun a b : SelfcoreTowerCell frame.owner q =>
      markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ∧
    T1T2Collapse (fun a b : SelfcoreTowerCell frame.owner q =>
      markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ⟨frame.entry q,frame.entryIn q⟩) ∧
    MarkedTowerPhysicalTreeBodyAdmissible (children q fat)
end
section

def MarkedTowerPhysicalTreeFaithfulReturns {C : Type u} : MarkedTowerPhysicalTreeCode C → Prop
  | .node frame sources children =>
    ∀ q fat,
      markedTowerPhysicalTreeRelation (children q fat)=
        returnRelation (markedTowerPhysicalTreeRelation (.node frame sources children))
          (fun a => frame.owner a=q) ⟨frame.entry q,frame.entryIn q⟩ ∧
      MarkedTowerPhysicalTreeFaithfulReturns (children q fat)
end
section

noncomputable def markedTowerPhysicalTreeInternal {C : Type u}
    (frame : MarkedTowerPhysicalLevelFrame C)
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q))) (a b : C) : Prop :=
  ∃ q,∃ ha : frame.owner a=q,∃ hb : frame.owner b=q,∃ fat : MarkedTowerPhysicalCellFat frame q,
    markedTowerPhysicalTreeRelation (children q fat) (some ⟨a,ha⟩) (some ⟨b,hb⟩)
end
section

def MarkedTowerPhysicalTreeIndependentCoreCells {C : Type u} :
    MarkedTowerPhysicalTreeCode C → (C → Prop) → Prop
  | .node frame _ children => fun marks =>
    (∀ q,q≠frame.root → ∀ S e,
      HierarchyDescent (markedTowerPhysicalTreeInternal frame children) (fun a => frame.owner a=q) (frame.entry q) S e →
      (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a) ∧
    ∀ q fat,MarkedTowerPhysicalTreeIndependentCoreCells (children q fat)
      (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)
end
section

def MarkedTowerPhysicalTreeNativeLevels {C : Type u} :
    MarkedTowerPhysicalTreeCode C → (C → Prop) → Option C → Prop
  | .node frame sources children => fun marks ret =>
    LevelMarkedFlatSpec frame.outer.val frame.root
      (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q))
      (ret.map frame.owner) ∧
    ∀ q fat,MarkedTowerPhysicalTreeNativeLevels (children q fat)
      (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)
      (some none)
end
section
variable {C : Type u}
noncomputable def markedTowerFinitePhysicalCodesDecode : (fuel : Nat) → {C : Type u} →
    (vertices : FiniteListing C) → MarkedTowerFinitePhysicalCodes fuel vertices → MarkedTowerPhysicalTreeCode C
  | 0,_,_,code => PEmpty.elim code
  | fuel+1,_,vertices,code =>
      let frame := markedTowerFiniteEntryLevelFrame vertices code.fst
      .node frame code.snd.1 (fun q fat => markedTowerFinitePhysicalCodesDecode fuel
        (optionListing (subtypeListing vertices (fun a => frame.owner a=q))) (code.snd.2 ⟨q,fat⟩))
end
section

def markedTowerPhysicalTreePins {C : Type u} :
    MarkedTowerPhysicalTreeCode C → C → (C → Prop) → Prop
  | .node frame _ children => fun header marks => frame.entry frame.root=header ∧
    ∀ q fat,markedTowerPhysicalTreePins (children q fat)
      (some ⟨frame.entry q,frame.entryIn q⟩)
      (fun v => match v with
        | none => False
        | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)
end
section
variable {C : Type u}
noncomputable def MarkedTowerFiniteIndependentNativePopulation (fuel : Nat)
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C) :=
  {code : MarkedTowerFinitePhysicalCodes fuel vertices //
    let physical := markedTowerFinitePhysicalCodesDecode fuel vertices code
    MarkedTowerPhysicalTreeNativeLevels physical marks ret ∧
      MarkedTowerPhysicalTreeBodyAdmissible physical ∧ MarkedTowerPhysicalTreeFaithfulReturns physical ∧
        markedTowerPhysicalTreePins physical header marks ∧ MarkedTowerPhysicalTreeIndependentCoreCells physical marks}
end
section

def TowerPhysicalJointCore {C : Type u} (E : C → C → Prop) (header : C) (marks : C → Prop) : Prop :=
  (∀ a,marks a → T1T2Collapse E a) ∧
  (∀ T b,HierarchyDescent E (fun _ => True) header T b →
    ¬ T header → (∀ a,T a → ¬ marks a) → ∃ a,T=fun b => b=a)
end
section
variable {C : Type u}
abbrev MarkedTowerFiniteOriginalJointCoreGraphs (C : Type u) (header : C) (marks : C → Prop) :=
  {graph : StrongRootedGraph C header // TowerPhysicalJointCore graph.val header marks}
end
section
variable {C : Type u}
noncomputable def markedTowerFiniteEntryOwnerListing (vertices : FiniteListing C) :
    FiniteListing (MarkedTowerFiniteEntryOwner C) :=
  subtypeListing (generalPiListing vertices (fun _ => vertices)) _
end
section
variable {C : Type u}
noncomputable def markedTowerFiniteEntryLevelListing (vertices : FiniteListing C) :
    FiniteListing (MarkedTowerFiniteEntryLevel C) :=
  sigmaListing (markedTowerFiniteEntryOwnerListing vertices) (fun owner =>
    sigmaListing (subtypeListing vertices (fun a => owner.val a=a)) (fun root =>
      subtypeListing (strongRootedGraphListing (subtypeListing vertices (fun a => owner.val a=a)) root) _))
end
section
variable {C : Type u}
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
end
section
variable {C : Type u}
noncomputable def markedTowerFiniteIndependentNativePopulationListing (fuel : Nat)
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C) :
    FiniteListing (MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks ret) :=
  subtypeListing (markedTowerFinitePhysicalCodesListing fuel vertices) _
end
section

theorem marked_tower_physical_tree_internal_ALL_cell_edges {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C) (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
    MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q))) (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) (a b : SelfcoreTowerCell frame.owner q)
    : markedTowerPhysicalTreeInternal frame children a.val b.val ↔ markedTowerPhysicalTreeRelation (children q fat) (some a) (some b) := by sorry
end
section
variable {V : Type u}
theorem singleton_collapse {E : V → V → Prop} {root : V} (single : ∀ v, v = root) : T1T2Collapse E root := by sorry
end
section

noncomputable def markedTowerPhysicalTreeInflationData {C : Type u}
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (admissible : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children)) :
    SingleEntryInflationData frame.outer.val frame.owner frame.entry where
  internal := markedTowerPhysicalTreeInternal frame children
  internal_supported := by rintro a b ⟨q,ha,hb,_,_⟩; exact ha.trans hb.symm
  internal_loopless := by
    rintro a ⟨q,ha,hb,fat,edge⟩
    exact (admissible q fat).1.2.1 ⟨a,ha⟩ edge
  internal_strong := by
    intro a b same
    by_cases fat : MarkedTowerPhysicalCellFat frame (frame.owner a)
    · have path := (admissible (frame.owner a) fat).1.1 ⟨a,rfl⟩ ⟨b,same.symm⟩
      apply reach_map Subtype.val ?_ path
      intro x y edge
      exact ⟨x.property,y.property,(frame.owner a),x.property,y.property,fat,edge⟩
    · have equal : a=b := by
        apply Classical.byContradiction
        intro different
        exact fat ⟨a,b,rfl,same.symm,different⟩
      subst b
      exact .refl
  internal_hu := by
    intro q
    apply hu_from_induced ⟨frame.entry q,frame.entryIn q⟩
    by_cases fat : MarkedTowerPhysicalCellFat frame q
    · have same : inducedRelation (markedTowerPhysicalTreeInternal frame children) (fun a => frame.owner a=q)=
          (fun a b => markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) := by
        funext a b
        exact propext (marked_tower_physical_tree_internal_ALL_cell_edges frame children q fat a b)
      rw [same]
      exact collapse_hu (admissible q fat).1.2.2
    · apply collapse_hu
      apply singleton_collapse
      intro a
      apply Subtype.ext
      apply Classical.byContradiction
      intro different
      exact fat ⟨a.val,frame.entry q,a.property,frame.entryIn q,different⟩
  outgoing := fun a r => ∃ arc : SelfcoreTowerArc frame.outer.val,
    ∃ ha : frame.owner a=arc.val.1,arc.val.2=r ∧ (sources arc).val ⟨a,ha⟩
  outgoing_supported := by
    rintro a r ⟨arc,ha,target,_⟩
    exact ha.symm ▸ target ▸ arc.property
  outgoing_covered := by
    intro q r edge
    let arc : SelfcoreTowerArc frame.outer.val := ⟨(q,r),edge⟩
    obtain ⟨a,selected⟩ := (sources arc).property
    exact ⟨a.val,a.property,arc,a.property,rfl,selected⟩
end
section
variable {C : Type u}
theorem marked_tower_finite_independent_native_population_ENTIRE_original_core (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (finite :
    MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks none) : TowerPhysicalJointCore (markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode
    fuel vertices finite.val)) header marks := by sorry
end
section

theorem marked_tower_physical_tree_ENTIRE_independent_inflation {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (sources : ∀ arc :
    SelfcoreTowerArc frame.outer.val, {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a}) (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
    MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q))) (admissible : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children)) :
    singleEntryInflationRelation (markedTowerPhysicalTreeInflationData vertices frame sources children admissible)= markedTowerPhysicalTreeRelation (.node frame sources children)
    := by sorry
end
section
variable {V : Type u} {Q : Type v}
theorem single_entry_inflation_fat_entry_root_validity_iff {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} (data : SingleEntryInflationData outer label entry) (vertices :
    FiniteListing V) (entryIn : ∀ q,label (entry q)=q) (loopless : Loopless outer) (strong : Strong outer) (q : Q) : T1T2Collapse (singleEntryInflationRelation data) (entry q) ↔
    T1T2Collapse outer q := by sorry
end
section
variable {V : Type u} {Q : Type v}
noncomputable def selfcoreIndependentInflationState (vertices : FiniteListing V)
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (root : Q) (outer : StrongRootedGraph Q root)
    (data : SingleEntryInflationData outer.val label entry) (marks : V → Prop) : MarkedStrongState.{u} where
  carrier := V
  vertices := vertices
  relation := singleEntryInflationRelation data
  header := entry root
  marks := marks
  strong := single_entry_inflation_strong data entryIn outer.property.2.1 outer.property.1
  headerValid := (single_entry_inflation_fat_entry_root_validity_iff data vertices entryIn
    outer.property.2.1 outer.property.1 root).mpr outer.property.2.2
end
section
variable {C : Type u}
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
end
section
variable {C : Type u}
noncomputable def markedTowerFiniteOriginalJointCoreGraphListing (vertices : FiniteListing C)
    (header : C) (marks : C → Prop) : FiniteListing (MarkedTowerFiniteOriginalJointCoreGraphs C header marks) :=
  subtypeListing (strongRootedGraphListing vertices header) _
end
section
variable {C : Type u}
theorem marked_tower_finite_original_ENTIRE_independent_native_exists (vertices : FiniteListing C) (header : C) (marks : C → Prop) (graph : MarkedTowerFiniteOriginalJointCoreGraphs
    C header marks) : ∃ finite : MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices header marks none,
    markedTowerFiniteIndependentNativeToOriginal _ vertices header marks finite=graph := by sorry
end
section
variable {C : Type u}
noncomputable def markedTowerFiniteOriginalToIndependentNative
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (graph : MarkedTowerFiniteOriginalJointCoreGraphs C header marks) :
    MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices header marks none :=
  Classical.choose (marked_tower_finite_original_ENTIRE_independent_native_exists vertices header marks graph)
end
section

theorem marked_tower_original_tree_of_towers_ENTIRE_bijection {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) : (∀ graph :
    MarkedTowerFiniteOriginalJointCoreGraphs C header marks, markedTowerFiniteIndependentNativeToOriginal _ vertices header marks (markedTowerFiniteOriginalToIndependentNative
    vertices header marks graph)=graph) ∧ (∀ tree : MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices header marks none,
    markedTowerFiniteOriginalToIndependentNative vertices header marks (markedTowerFiniteIndependentNativeToOriginal _ vertices header marks tree)=tree) ∧ finiteCardinality
    ⟨markedTowerFiniteOriginalJointCoreGraphListing vertices header marks⟩= finiteCardinality ⟨markedTowerFiniteIndependentNativePopulationListing (2*vertices.elements.length+1)
    vertices header marks none⟩ := by sorry
end
section
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
noncomputable def markedTowerPhysicalLabelPool (color : Bool) :
    FiniteListing {a : C // a≠frame.entry frame.root ∧ decide (marks a)=color} :=
  subtypeListing vertices _
end
section
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
structure MarkedTowerPhysicalLabelAllocation where
  owner : C → frame.quotient
  entry : frame.quotient → C
  headerOwner : owner (frame.entry frame.root)=frame.root
  headerEntry : entry frame.root=frame.entry frame.root
  entryIn : ∀ q,owner (entry q)=q
  entryColor : ∀ q,q≠frame.root → decide (marks (entry q))=decide (marks (frame.entry q))
  populations : ∀ color q,
    (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color) (fun a => frame.owner a.val) q).elements.length =
    (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color) (fun a => owner a.val) q).elements.length
end
section
variable {V : Type u} {I : Type w}
abbrev ColorPopulationAssignment (vertices : FiniteListing V) (reference : V → I) :=
  {tag : V → I // ∀ i, (tagFiberListing vertices reference i).elements.length =
    (tagFiberListing vertices tag i).elements.length}
end
section
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
abbrev MarkedTowerPhysicalOwnerAssignments :=
  ∀ color : Bool, ColorPopulationAssignment (markedTowerPhysicalLabelPool vertices frame marks color)
    (fun a => frame.owner a.val)
end
section
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
abbrev MarkedTowerPhysicalLabelChoices := Sigma (fun assigned : MarkedTowerPhysicalOwnerAssignments vertices frame marks =>
  ∀ q : {q : frame.quotient // q≠frame.root},
    TagFiber (assigned (decide (marks (frame.entry q.val)))).val q.val)
end
section
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
noncomputable def markedTowerPhysicalAssignedOwner
    (assigned : MarkedTowerPhysicalOwnerAssignments vertices frame marks) (a : C) : frame.quotient :=
  if same : a=frame.entry frame.root then frame.root
  else (assigned (decide (marks a))).val ⟨a,same,rfl⟩
end
section
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
theorem marked_tower_physical_assigned_owner_ENTIRE_pool (assigned : MarkedTowerPhysicalOwnerAssignments vertices frame marks) (color : Bool) (a : {a : C // a≠frame.entry
    frame.root ∧ decide (marks a)=color}) : markedTowerPhysicalAssignedOwner vertices frame marks assigned a.val = (assigned color).val a := by sorry
end
section
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
noncomputable def markedTowerPhysicalChoicesToLabels
    (choices : MarkedTowerPhysicalLabelChoices vertices frame marks) :
    MarkedTowerPhysicalLabelAllocation vertices frame marks where
  owner := markedTowerPhysicalAssignedOwner vertices frame marks choices.fst
  entry q := if proper : q≠frame.root then (choices.snd ⟨q,proper⟩).val.val else frame.entry frame.root
  headerOwner := by simp [markedTowerPhysicalAssignedOwner]
  headerEntry := by simp
  entryIn q := by
    by_cases proper : q≠frame.root
    · simp only [dif_pos proper]
      exact (marked_tower_physical_assigned_owner_ENTIRE_pool vertices frame marks choices.fst _ (choices.snd ⟨q,proper⟩).val).trans (choices.snd ⟨q,proper⟩).property
    · have same : q=frame.root := Classical.not_not.mp proper
      subst q
      simp [markedTowerPhysicalAssignedOwner]
  entryColor q proper := by
    simp only [dif_pos proper]
    exact (choices.snd ⟨q,proper⟩).val.property.2
  populations color q := by
    have same : (fun a : {a : C // a≠frame.entry frame.root ∧ decide (marks a)=color} =>
        markedTowerPhysicalAssignedOwner vertices frame marks choices.fst a.val) = (choices.fst color).val :=
      funext (marked_tower_physical_assigned_owner_ENTIRE_pool vertices frame marks choices.fst color)
    rw [same]
    exact (choices.fst color).property q
end
section
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
noncomputable def markedTowerPhysicalLabelsToChoices
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) :
    MarkedTowerPhysicalLabelChoices vertices frame marks := by
  let assigned : MarkedTowerPhysicalOwnerAssignments vertices frame marks :=
    fun color => ⟨fun a => allocation.owner a.val,allocation.populations color⟩
  refine ⟨assigned,fun q => ⟨⟨allocation.entry q.val,?_,allocation.entryColor q.val q.property⟩,allocation.entryIn q.val⟩⟩
  intro same
  exact q.property ((allocation.entryIn q.val).symm.trans ((congrArg allocation.owner same).trans allocation.headerOwner))
end
section
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
theorem marked_tower_physical_labels_choices_ENTIRE_left_inverse (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) : markedTowerPhysicalChoicesToLabels
    vertices frame marks (markedTowerPhysicalLabelsToChoices vertices frame marks allocation)=allocation := by sorry
end
section
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
theorem marked_tower_physical_labels_choices_ENTIRE_right_inverse (choices : MarkedTowerPhysicalLabelChoices vertices frame marks) : markedTowerPhysicalLabelsToChoices vertices
    frame marks (markedTowerPhysicalChoicesToLabels vertices frame marks choices)=choices := by sorry
end
section
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
noncomputable def markedTowerPhysicalLabelAllocationChoicesIso :
    LabelIso (MarkedTowerPhysicalLabelAllocation vertices frame marks) (MarkedTowerPhysicalLabelChoices vertices frame marks) where
  forward := markedTowerPhysicalLabelsToChoices vertices frame marks
  backward := markedTowerPhysicalChoicesToLabels vertices frame marks
  left_inverse := marked_tower_physical_labels_choices_ENTIRE_left_inverse vertices frame marks
  right_inverse := marked_tower_physical_labels_choices_ENTIRE_right_inverse vertices frame marks
end
section
variable {V : Type u} {I : Type w}
noncomputable def colorPopulationAssignmentListing (vertices : FiniteListing V)
    (classes : FiniteListing I) (reference : V → I) :
    FiniteListing (ColorPopulationAssignment vertices reference) :=
  subtypeListing (generalPiListing vertices (fun _ => classes))
    (fun tag => ∀ i, (tagFiberListing vertices reference i).elements.length =
      (tagFiberListing vertices tag i).elements.length)
end
section
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
noncomputable def markedTowerPhysicalOwnerAssignmentsListing :
    FiniteListing (MarkedTowerPhysicalOwnerAssignments vertices frame marks) :=
  generalPiListing boolListing (fun color => colorPopulationAssignmentListing
    (markedTowerPhysicalLabelPool vertices frame marks color) frame.vertices (fun a => frame.owner a.val))
end
section
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
noncomputable def markedTowerPhysicalLabelChoicesListing :
    FiniteListing (MarkedTowerPhysicalLabelChoices vertices frame marks) :=
  sigmaListing (markedTowerPhysicalOwnerAssignmentsListing vertices frame marks) (fun assigned =>
    generalPiListing (subtypeListing frame.vertices (fun q => q≠frame.root)) (fun q =>
      tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks (decide (marks (frame.entry q.val))))
        (assigned (decide (marks (frame.entry q.val)))).val q.val))
end
section
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
noncomputable def markedTowerPhysicalLabelAllocationListing :
    FiniteListing (MarkedTowerPhysicalLabelAllocation vertices frame marks) :=
  listingViaLabels (markedTowerPhysicalLabelAllocationChoicesIso vertices frame marks)
    (markedTowerPhysicalLabelChoicesListing vertices frame marks)
end
section
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
theorem marked_tower_physical_ENTIRE_label_allocation_cell_factor_count : finiteCardinality ⟨markedTowerPhysicalLabelAllocationListing vertices frame marks⟩ =
    (boolListing.elements.map (fun color => Factorial (markedTowerPhysicalLabelPool vertices frame marks color).elements.length / (frame.vertices.elements.map (fun q => Factorial
    (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color) (fun a => frame.owner a.val) q).elements.length)).prod)).prod * ((subtypeListing frame.vertices (fun
    q => q≠frame.root)).elements.map (fun q => selectionSize (subtypeListing vertices (fun a => frame.owner a=q.val)).elements (fun a => decide (marks a.val)=decide (marks
    (frame.entry q.val))))).prod := by sorry
end
section

structure OriginalTowerReturnNode (state : MarkedStrongState.{u}) where
  region : state.carrier → Prop
  entry : {v // region v}
  descent : HierarchyDescent state.relation (fun _ => True) state.header region entry.val
  outsideHeader : ¬ region state.header
end
section
variable {V : Type u}
theorem descent_hierarchy {E : V → V → Prop} {S T : V → Prop} {root e : V} (initial : EntryHierarchy E S root) (descent : HierarchyDescent E S root T e) : EntryHierarchy E T e :=
    by sorry
end
section
variable {V : Type u}
theorem entry_from_child {E : V → V → Prop} {S : V → Prop} {root : V} (hierarchy : EntryHierarchy E S root) : ∀ u v, ¬ S u → S v → E u v → v = root := by sorry
end
section

theorem original_tower_node_strong (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state) (a b : state.carrier) (first : node.region a) (second : node.region b) :
    Reach (inside state.relation node.region) a b := by sorry
end
section
variable {V : Type u}
theorem return_base_reducible {E : V → V → Prop} {S : V → Prop} {b : {v // S v}} {h : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (entry : ∀ a d, ¬ S a → S d → E a d → d
    = b.val) (strong : Strong E) (blockStrong : ∀ a d, S a → S d → Reach (inside E S) a d) (outsideRoot : ¬ S h) (original : T1T2Collapse E h) : T1T2Collapse (returnRelation E S b)
    (some b) ∧ T1T2Collapse (returnRelation E S b) none := by sorry
end
section
variable {V : Type u} {Q : Type v}
theorem return_flow {E : V → V → Prop} {S : V → Prop} {b x : {q // S q}} {h : V} (strong : Strong E) (blockStrong : ∀ a d, S a → S d → Reach (inside E S) a d) (outsideRoot : ¬ S h)
    : Flow (returnRelation E S b) (some x) := by sorry
end
section
variable {V : Type u}
theorem return_flow_from_return {E : V → V → Prop} {S : V → Prop} {b : {q // S q}} (blockStrong : ∀ a d, S a → S d → Reach (inside E S) a d) : Flow (returnRelation E S b) none :=
    by sorry
end
section

noncomputable def OriginalTowerReturnNode.returnState (state : MarkedStrongState.{u})
    (node : OriginalTowerReturnNode state) : MarkedStrongState.{u} := by
  have root := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have ambient := entry_from_child (descent_hierarchy root node.descent)
  have localStrong := original_tower_node_strong state node
  have strong : Strong (returnRelation state.relation node.region node.entry) := by
    intro a b
    cases a with
    | none => exact return_flow_from_return localStrong b
    | some a => exact return_flow state.strong localStrong node.outsideHeader b
  exact {
    carrier := Option {v // node.region v}
    vertices := optionListing (subtypeListing state.vertices node.region)
    relation := returnRelation state.relation node.region node.entry
    header := some node.entry
    marks := fun v => match v with
      | none => False
      | some a => state.marks a.val ∧ a ≠ node.entry
    strong := strong
    headerValid := (return_base_reducible state.vertices.elements state.vertices.complete ambient state.strong
      localStrong node.outsideHeader state.headerValid).1 }
end
section

structure TowerPhysicalAncestorFrame (state : MarkedStrongState.{u}) (depth : Nat) where
  region : Nat → state.carrier → Prop
  header : Nat → state.carrier
  representative : Nat → state.carrier
  initial : region 0 = fun _ => True
  initialHeader : header 0 = state.header
  proper : ∀ i, i < depth → region i (representative i) ∧ representative i ≠ header i
  nextRegion : ∀ i, i < depth → region (i + 1) = ChildRegion state.relation (region i) (header i) (representative i)
  nextEntry : ∀ i, i < depth → ChildRegion state.relation (region i) (header i) (representative i) (header (i + 1))
  nextHierarchy : ∀ i, i < depth → EntryHierarchy state.relation
    (ChildRegion state.relation (region i) (header i) (representative i)) (header (i + 1))
end
section

theorem tower_ancestor_frame_nested (state : MarkedStrongState.{u}) {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth) (i j : Nat) (ordered : i ≤ j) (bounded : j ≤
    depth) (v : state.carrier) (member : frame.region j v) : frame.region i v := by sorry
end
section

theorem tower_ancestor_frame_node (state : MarkedStrongState.{u}) {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth) (i : Nat) (bounded : i ≤ depth) : HierarchyDescent
    state.relation (fun _ => True) state.header (frame.region i) (frame.header i) := by sorry
end
section

noncomputable def markedTowerOriginalAncestorNode (state : MarkedStrongState.{u})
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) : OriginalTowerReturnNode state := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have path := tower_ancestor_frame_node state ancestor d (by omega)
  refine ⟨ancestor.region d,⟨ancestor.header d,descent_header_in hierarchy path⟩,path,?_⟩
  intro member
  have first := tower_ancestor_frame_nested state ancestor 1 d (by omega) (by omega) state.header member
  rw [ancestor.nextRegion 0 (by omega)] at first
  exact first.2.1 ancestor.initialHeader.symm
end
section
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
noncomputable def MarkedTowerOriginalAncestorNumericParent :=
  OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (ret : Option C)
abbrev markedTowerFiniteNativeChildMarks (q : frame.quotient) :
    Option (SelfcoreTowerCell frame.owner q) → Prop :=
  fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (ret : Option C)
abbrev MarkedTowerFiniteNativeRecursiveChildren :=
  ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
    MarkedTowerFiniteIndependentNativePopulation fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
      (some ⟨frame.entry q.val,frame.entryIn q.val⟩) (markedTowerFiniteNativeChildMarks frame marks q.val) (some none)
end
section
variable {V : Type u}
structure LevelSlotColorSpec (h : V) (marks children : V → Prop) (ret : Option V) : Prop where
  markNonroot : ∀ v, marks v → v ≠ h
  childNonroot : ∀ v, children v → v ≠ h
  disjoint : ∀ v, marks v → ¬ children v
  properReturn : ∀ r, ret = some r → r ≠ h ∧ ¬ marks r ∧ ¬ children r
end
section

def markedTowerPhysicalChildSlots {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
    (q : frame.quotient) : Prop := q≠frame.root ∧ MarkedTowerPhysicalCellFat frame q
end
section

def markedTowerPhysicalSingletonSlots {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (q : frame.quotient) : Prop :=
  q≠frame.root ∧ (∃ a,marks a ∧ frame.owner a=q) ∧ ¬ MarkedTowerPhysicalCellFat frame q
end
section
variable {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (ret : Option frame.quotient)
variable (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
  (markedTowerPhysicalChildSlots frame) ret)
variable (indexing : LabelIso (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
  {q : frame.quotient // markedTowerPhysicalChildSlots frame q})
abbrev MarkedTowerPhysicalNativeOuter :=
  LevelMarkedFlatGraph frame.quotient frame.root
    (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q) ret
end
section
variable {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (ret : Option frame.quotient)
variable (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
  (markedTowerPhysicalChildSlots frame) ret)
variable (indexing : LabelIso (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
  {q : frame.quotient // markedTowerPhysicalChildSlots frame q})
abbrev MarkedTowerPhysicalNativeSources (outer : MarkedTowerPhysicalNativeOuter frame marks ret) :=
  ∀ arc : SelfcoreTowerArc outer.val,
    {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a}
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (ret : Option C)
abbrev MarkedTowerFiniteNativeRecursiveNodeContents :=
  Sigma (fun outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) =>
    MarkedTowerPhysicalNativeSources frame marks (ret.map frame.owner) outer ×
      MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (ret : Option C)
variable (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
  (markedTowerPhysicalChildSlots frame) (ret.map frame.owner))
variable (indexing : LabelIso (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
  {q : frame.quotient // markedTowerPhysicalChildSlots frame q})
abbrev MarkedTowerFiniteNativePhysicalChildren :=
  ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
    MarkedTowerFinitePhysicalCodes fuel (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (ret : Option C)
variable (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
  (markedTowerPhysicalChildSlots frame) (ret.map frame.owner))
variable (indexing : LabelIso (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
  {q : frame.quotient // markedTowerPhysicalChildSlots frame q})
abbrev MarkedTowerFiniteNativePhysicalContents :=
  Sigma (fun outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) =>
    MarkedTowerPhysicalNativeSources frame marks (ret.map frame.owner) outer ×
      MarkedTowerFiniteNativePhysicalChildren fuel vertices frame)
end
section
variable {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (ret : Option frame.quotient)
variable (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
  (markedTowerPhysicalChildSlots frame) ret)
variable (indexing : LabelIso (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
  {q : frame.quotient // markedTowerPhysicalChildSlots frame q})
abbrev MarkedTowerPhysicalNativeChildren :=
  ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
    MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q.val))
end
section
variable {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (ret : Option frame.quotient)
variable (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
  (markedTowerPhysicalChildSlots frame) ret)
variable (indexing : LabelIso (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
  {q : frame.quotient // markedTowerPhysicalChildSlots frame q})
abbrev MarkedTowerPhysicalNativeContents :=
  Sigma (fun outer : MarkedTowerPhysicalNativeOuter frame marks ret =>
    MarkedTowerPhysicalNativeSources frame marks ret outer × MarkedTowerPhysicalNativeChildren frame)
end
section
variable {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (ret : Option frame.quotient)
variable (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
  (markedTowerPhysicalChildSlots frame) ret)
variable (indexing : LabelIso (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
  {q : frame.quotient // markedTowerPhysicalChildSlots frame q})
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
end
section
variable {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (ret : Option frame.quotient)
variable (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
  (markedTowerPhysicalChildSlots frame) ret)
variable (indexing : LabelIso (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
  {q : frame.quotient // markedTowerPhysicalChildSlots frame q})
noncomputable def markedTowerPhysicalNativeContentsCode
    (contents : MarkedTowerPhysicalNativeContents frame marks ret) : MarkedTowerPhysicalTreeCode C :=
  .node (markedTowerPhysicalNativeContentsFrame frame marks ret contents.fst) contents.snd.1
    (fun q fat => contents.snd.2 ⟨q,fat⟩)
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (ret : Option C)
variable (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
  (markedTowerPhysicalChildSlots frame) (ret.map frame.owner))
variable (indexing : LabelIso (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
  {q : frame.quotient // markedTowerPhysicalChildSlots frame q})
noncomputable def markedTowerFiniteNativePhysicalContentsDecode
    (contents : MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks ret) :
    MarkedTowerPhysicalTreeCode C :=
  markedTowerPhysicalNativeContentsCode frame marks (ret.map frame.owner)
    ⟨contents.fst,contents.snd.1,fun q => markedTowerFinitePhysicalCodesDecode fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))) (contents.snd.2 q)⟩
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (ret : Option C)
noncomputable def markedTowerFiniteNativeRecursiveNodeChildren
    (node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret)
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)) :=
  markedTowerFinitePhysicalCodesDecode fuel
    (optionListing (subtypeListing vertices (fun a => frame.owner a=q))) (node.snd.2 ⟨q,fat⟩).val
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (ret : Option C)
noncomputable def markedTowerFiniteNativeRecursiveNodePhysicalContents
    (node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret) :
    MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks ret :=
  ⟨node.fst,node.snd.1,fun q => (node.snd.2 q).val⟩
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (ret : Option C)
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
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
abbrev MarkedTowerFiniteReturnedSourceTargets (q : frame.quotient) :=
  {r : frame.quotient // outer.val q r}
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop)
noncomputable def markedTowerFiniteRootDecodedChildren
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :=
  markedTowerFinitePhysicalCodesDecode fuel
    (optionListing (subtypeListing vertices (fun a => frame.owner a=q))) (children ⟨q,fat⟩).val
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
abbrev MarkedTowerFiniteReturnedCellSources (q : frame.quotient) :=
  {sources : SelfcoreTowerCell frame.owner q → MarkedTowerFiniteReturnedSourceTargets frame marks ret outer q → Prop //
    (∀ r,∃ a,sources a r) ∧ ∀ fat a,(∃ r,sources a r) ↔
      markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none}
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
abbrev MarkedTowerFiniteReturnedShooters (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :=
  {a : SelfcoreTowerCell frame.owner q //
    markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none}
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
abbrev MarkedTowerFiniteReturnedNonReturnTargets (q : frame.quotient) :=
  {r : frame.quotient // ret.map frame.owner≠some r ∧ outer.val q r}
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
abbrev MarkedTowerFiniteReturnedFatSplit (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :=
  {data : (MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat → Prop) ×
      (MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat →
        MarkedTowerFiniteReturnedNonReturnTargets frame marks ret outer q → Prop) //
    ((∃ a,data.1 a) ↔ levelActualReturnShot outer.val (ret.map frame.owner) q=true) ∧
    (∀ r,∃ a,data.2 a r) ∧ ∀ a,¬ data.1 a → ∃ r,data.2 a r}
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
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
end
section
variable {X R : Type u}
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
variable (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) (depth : Nat)
abbrev MarkedTowerFiniteRoutedCellSources :=
  {data : MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q ×
      (MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat → Fin (depth+1)) //
    ∀ a,data.2 a≠Fin.last depth ↔
      ((markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat).forward data.1).val.1 a}
end
section
variable {C : Type u}
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (fuel : Nat)
variable (frame : MarkedTowerPhysicalLevelFrame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
variable (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) //
  MarkedTowerFiniteNativeRecursiveNodeCompatible fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node})
variable (graph : markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val))=(MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)
noncomputable def markedTowerFiniteAncestorNodeChildSlot : frame.quotient :=
  frame.owner (some ⟨ancestor.representative d,(ancestor.proper d (by omega)).1⟩)
end
section

def towerAncestorReturnChild (state : MarkedStrongState.{u}) (d : Nat)
    (frame : TowerPhysicalAncestorFrame state (d + 1)) :
    Option {a // frame.region d a} → Prop
  | none => False
  | some a => frame.region (d + 1) a.val
end
section
variable {C : Type u}
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (fuel : Nat)
variable (frame : MarkedTowerPhysicalLevelFrame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
variable (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) //
  MarkedTowerFiniteNativeRecursiveNodeCompatible fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node})
variable (graph : markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val))=(MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)
include graph
theorem marked_tower_finite_ancestor_ENTIRE_actual_child_cell : ∀ v,towerAncestorReturnChild state d ancestor v ↔ frame.owner v=markedTowerFiniteAncestorNodeChildSlot state d
    ancestor positive frame := by sorry
end
section

def towerAncestorParentSource (state : MarkedStrongState.{u}) (d : Nat)
    (frame : TowerPhysicalAncestorFrame state (d + 1)) (a : {b // frame.region (d + 1) b}) :
    {b // frame.region d b} :=
  ⟨a.val, tower_ancestor_frame_nested state frame d (d + 1) (by omega) (by omega) a.val a.property⟩
end
section
variable {C : Type u}
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (fuel : Nat)
variable (frame : MarkedTowerPhysicalLevelFrame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
variable (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) //
  MarkedTowerFiniteNativeRecursiveNodeCompatible fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node})
variable (graph : markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val))=(MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)
noncomputable def markedTowerFiniteAncestorNodeCellLabels :
    LabelIso {a // ancestor.region (d+1) a}
      (SelfcoreTowerCell frame.owner (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)) where
  forward a := ⟨some (towerAncestorParentSource state d ancestor a),
    (marked_tower_finite_ancestor_ENTIRE_actual_child_cell state d ancestor positive fuel frame node graph _).mp a.property⟩
  backward a := match value : a.val with
    | none => False.elim ((marked_tower_finite_ancestor_ENTIRE_actual_child_cell state d ancestor positive fuel frame node graph none).mpr (value ▸ a.property))
    | some b => ⟨b.val,(marked_tower_finite_ancestor_ENTIRE_actual_child_cell state d ancestor positive fuel frame node graph (some b)).mpr (value ▸ a.property)⟩
  left_inverse a := Subtype.ext rfl
  right_inverse a := by
    apply Subtype.ext
    cases a with
    | mk v member =>
      cases v with
      | none => exact False.elim ((marked_tower_finite_ancestor_ENTIRE_actual_child_cell state d ancestor positive fuel frame node graph none).mpr member)
      | some b => rfl
end
section

def firstExitLayer : (depth : Nat) → (Fin depth → Bool) → Option (Fin depth)
  | 0, _ => none
  | depth + 1, hit => if hit 0 = true then some 0 else
      (firstExitLayer depth (fun i => hit i.succ)).map Fin.succ
end
section

def TowerPhysicalAncestorLayer (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (i : Fin depth) (v : state.carrier) : Prop :=
  frame.region i.val v ∧ ¬ frame.region (i.val + 1) v
end
section

noncomputable def towerPhysicalLayerHit (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (a : state.carrier) (i : Fin depth) : Bool :=
  decide (∃ b, TowerPhysicalAncestorLayer state frame i b ∧ state.relation a b)
end
section

noncomputable def towerPhysicalMinimumExit (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (a : state.carrier) : Option (Fin depth) :=
  firstExitLayer depth (towerPhysicalLayerHit state frame a)
end
section
variable {C : Type u}
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (fuel : Nat)
variable (frame : MarkedTowerPhysicalLevelFrame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
variable (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) //
  MarkedTowerFiniteNativeRecursiveNodeCompatible fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node})
variable (graph : markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val))=(MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)
noncomputable def markedTowerFiniteAncestorNodeMinimum
    (a : SelfcoreTowerCell frame.owner (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)) : Option (Fin (d+1)) :=
  towerPhysicalMinimumExit state ancestor ((markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph).backward a).val
end
section
variable {X R : Type u}
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (fuel : Nat)
variable (frame : MarkedTowerPhysicalLevelFrame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
variable (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) //
  MarkedTowerFiniteNativeRecursiveNodeCompatible fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node})
variable (graph : markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val))=(MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)
variable (fat : MarkedTowerPhysicalCellFat frame (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame))
include graph
theorem marked_tower_finite_ancestor_ENTIRE_actual_shooter_minimum_tag_exists (a : MarkedTowerFiniteReturnedShooters fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor
    positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks node.val.snd.2 (markedTowerFiniteAncestorNodeChildSlot state d ancestor
    positive frame) fat) : ∃ i,markedTowerFiniteAncestorNodeMinimum state d ancestor positive fuel frame node graph a.val=some i := by sorry
end
section
variable {X R : Type u}
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (fuel : Nat)
variable (frame : MarkedTowerPhysicalLevelFrame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
variable (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) //
  MarkedTowerFiniteNativeRecursiveNodeCompatible fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node})
variable (graph : markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val))=(MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)
variable (fat : MarkedTowerPhysicalCellFat frame (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame))
noncomputable def markedTowerFiniteAncestorChosenChildFullExitTag
    (a : MarkedTowerFiniteReturnedShooters fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
      (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks node.val.snd.2
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat) : Fin (d+1) :=
  Classical.choose (marked_tower_finite_ancestor_ENTIRE_actual_shooter_minimum_tag_exists state d ancestor positive fuel frame node graph fat a)
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop)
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
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (header : C) (root : frame.entry frame.root=header)
abbrev MarkedTowerFiniteReturnedLiftContents :=
  Sigma (fun outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) =>
    Sigma (fun children : {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks //
        MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children} =>
      ∀ q,MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children.val q))
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
abbrev MarkedTowerFiniteReturnedSourceRows :=
  ∀ q : frame.quotient,
    {sources : SelfcoreTowerCell frame.owner q → MarkedTowerFiniteReturnedSourceTargets frame marks ret outer q → Prop //
      ∀ r,∃ a,sources a r}
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
noncomputable def MarkedTowerFiniteReturnedSourceCoverage
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (rows : MarkedTowerFiniteReturnedSourceRows frame marks ret outer) : Prop :=
  ∀ q fat a,(∃ r,(rows q).val a r) ↔
    markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
noncomputable def markedTowerFiniteReturnedCoveredRowsCellLabels :
    LabelIso
      {rows : MarkedTowerFiniteReturnedSourceRows frame marks ret outer //
        MarkedTowerFiniteReturnedSourceCoverage fuel vertices frame marks ret outer children rows}
      (∀ q,MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q) where
  forward rows q := ⟨(rows.val q).val,(rows.val q).property,rows.property q⟩
  backward cells := ⟨fun q => ⟨(cells q).val,(cells q).property.1⟩,fun q => (cells q).property.2⟩
  left_inverse := by intro rows; apply Subtype.ext; funext q; apply Subtype.ext; rfl
  right_inverse := by intro cells; funext q; apply Subtype.ext; rfl
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
noncomputable def markedTowerFiniteReturnedSourceRowsLabels :
    LabelIso (MarkedTowerPhysicalNativeSources frame marks (ret.map frame.owner) outer)
      (MarkedTowerFiniteReturnedSourceRows frame marks ret outer) where
  forward sources q := ⟨fun a r => (sources ⟨(q,r.val),r.property⟩).val a,
    fun r => (sources ⟨(q,r.val),r.property⟩).property⟩
  backward rows arc := ⟨fun a => (rows arc.val.1).val a ⟨arc.val.2,arc.property⟩,
    (rows arc.val.1).property ⟨arc.val.2,arc.property⟩⟩
  left_inverse := by intro sources; funext arc; apply Subtype.ext; rfl
  right_inverse := by intro rows; funext q; apply Subtype.ext; rfl
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
theorem marked_tower_finite_returned_ENTIRE_local_compatibility_iff (header : C) (root : frame.entry frame.root=header) (sources : MarkedTowerPhysicalNativeSources frame marks
    (ret.map frame.owner) outer) (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) : MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices
    frame header marks ret ⟨outer,sources,children⟩ ↔ MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children ∧ MarkedTowerFiniteReturnedSourceCoverage fuel vertices
    frame marks ret outer children ((markedTowerFiniteReturnedSourceRowsLabels frame marks ret outer).forward sources) := by sorry
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (header : C) (root : frame.entry frame.root=header)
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
end
section
variable {C : Type u}
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (fuel : Nat)
variable (frame : MarkedTowerPhysicalLevelFrame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
variable (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) //
  MarkedTowerFiniteNativeRecursiveNodeCompatible fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node})
variable (graph : markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val))=(MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)
noncomputable def markedTowerFiniteAncestorNodeLiftContents :=
  (markedTowerFiniteReturnedLiftContentsLabels fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header node.property.1).forward node
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
noncomputable def markedTowerFiniteReturnedInheritedPhysicalProfile
    (q : frame.quotient) (sources : MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q)
    (a : SelfcoreTowerCell frame.owner q) : Prop :=
  ∃ r : MarkedTowerFiniteReturnedSourceTargets frame marks ret outer q,
    ret.map frame.owner=some r.val ∧ sources.val a r
end
section
variable {C : Type u}
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (fuel : Nat)
variable (frame : MarkedTowerPhysicalLevelFrame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
variable (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) //
  MarkedTowerFiniteNativeRecursiveNodeCompatible fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node})
variable (graph : markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val))=(MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)
noncomputable def markedTowerFiniteAncestorNodeInheritedProfile :=
  let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
  markedTowerFiniteReturnedInheritedPhysicalProfile fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) contents.fst contents.snd.fst.val
    (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)
    (contents.snd.snd (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame))
end
section
variable {X R : Type u}
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (fuel : Nat)
variable (frame : MarkedTowerPhysicalLevelFrame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
variable (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) //
  MarkedTowerFiniteNativeRecursiveNodeCompatible fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node})
variable (graph : markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val))=(MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)
variable (fat : MarkedTowerPhysicalCellFat frame (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame))
include graph
theorem marked_tower_finite_ancestor_ENTIRE_actual_shooter_tag_inherited (a : MarkedTowerFiniteReturnedShooters fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor
    positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks node.val.snd.2 (markedTowerFiniteAncestorNodeChildSlot state d ancestor
    positive frame) fat) : markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node graph fat a≠Fin.last d ↔
    markedTowerFiniteAncestorNodeInheritedProfile state d ancestor positive fuel frame node a.val := by sorry
end
section
variable {X R : Type u}
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (fuel : Nat)
variable (frame : MarkedTowerPhysicalLevelFrame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
variable (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) //
  MarkedTowerFiniteNativeRecursiveNodeCompatible fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node})
variable (graph : markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val))=(MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)
variable (fat : MarkedTowerPhysicalCellFat frame (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame))
noncomputable def markedTowerFiniteAncestorChosenChildRoutedSources :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    MarkedTowerFiniteRoutedCellSources fuel parent.vertices frame parent.marks (some none) contents.fst contents.snd.fst.val
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat d := by
  dsimp only
  refine ⟨((markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node).snd.snd
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame),
    markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node graph fat),?_⟩
  intro a
  exact marked_tower_finite_ancestor_ENTIRE_actual_shooter_tag_inherited state d ancestor positive fuel frame node graph fat a
end
section
variable {C : Type u}
abbrev MarkedTowerFiniteEntryShape (C : Type u) :=
  Sigma (fun owner : MarkedTowerFiniteEntryOwner C =>
    {root : MarkedTowerFiniteEntrySlot owner // ∀ a,owner.val a=root.val → a=root.val})
end
section
variable {V : Type u}
def flatToStrongRootedGraph {h : V} (graph : ValidFlatGraph V h) : StrongRootedGraph V h :=
  ⟨graph.val, graph.property.1, graph.property.2.2.1, graph.property.2.2.2 h⟩
end
section
variable {V : Type u}
def ForestBranch (forest : RootedFocusForest V) (v : V) : Prop :=
  ∃ d e, d ≠ e ∧ ForestArc forest d v ∧ ForestArc forest e v
end
section
variable {V : Type u}
def ForestDirectSet (forest : RootedFocusForest V) :=
  {direct : V → Prop // ∀ v, direct v ∨ ForestBranch forest v}
end
section
variable {V : Type u}
def ForestDirectPairs (V : Type u) := Sigma (fun forest : RootedFocusForest V => ForestDirectSet forest)
end
section
variable {V : Type u}
def FocusAssembly (V : Type u) := {pair : ForestDirectPairs V //
  ∀ v, ∃ d, pair.snd.val d ∧ Reach (ForestArc pair.fst) d v}
end
section
variable {V : Type u}
def SiblingVertex {h : V} (tree : RootedParentTree V h) (p : V) :=
  {v // TreeChild tree p v}
end
section
variable {V : Type u}
structure TreeLocalData {h : V} (tree : RootedParentTree V h) where
  assemblies : ∀ p, FocusAssembly (SiblingVertex tree p)
  escape : V → Prop
  rootEscape : ¬ escape h
  childlessEscape : ∀ x, x ≠ h → (∀ c, ¬ TreeChild tree x c) → escape x
end
section
variable {V : Type u}
noncomputable def assembledDirect {h : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) (v : V) : Prop := by
  classical
  exact if root : v = h then False else
    (inputs.assemblies (tree.parent v)).val.snd.val ⟨v, root, rfl⟩
end
section
variable {V : Type u}
noncomputable def assembledFocus {h : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) (v : V) : Option V := by
  classical
  exact if root : v = h then none else
    Option.map Subtype.val ((inputs.assemblies (tree.parent v)).val.fst.val ⟨v, root, rfl⟩)
end
section
variable {V : Type u}
theorem assembled_direct_or_two {h p c : V} {tree : RootedParentTree V h} (inputs : TreeLocalData tree) (child : TreeChild tree p c) : assembledDirect inputs c ∨ ∃ d e, TreeChild
    tree p d ∧ TreeChild tree p e ∧ d ≠ e ∧ assembledFocus inputs d = some c ∧ assembledFocus inputs e = some c := by sorry
end
section
variable {V : Type u}
theorem assembled_direct_reach {h p c : V} {tree : RootedParentTree V h} (inputs : TreeLocalData tree) (child : TreeChild tree p c) : ∃ d, TreeChild tree p d ∧ assembledDirect
    inputs d ∧ Reach (GrammarFocusArc (h := h) (assembledFocus inputs)) d c := by sorry
end
section
variable {V : Type u}
theorem assembled_focus_acyclic {h : V} {tree : RootedParentTree V h} (inputs : TreeLocalData tree) : Acyclic (GrammarFocusArc (h := h) (assembledFocus inputs)) := by sorry
end
section
variable {V : Type u}
theorem assembled_focus_siblings {h : V} {tree : RootedParentTree V h} (inputs : TreeLocalData tree) : SiblingFocus tree (assembledFocus inputs) := by sorry
end
section
variable {V : Type u}
noncomputable def assembleTreeGrammar {h : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) : FlatGrammarData V h := by
  classical
  exact {
    tree := tree
    focus := assembledFocus inputs
    rootFocus := by simp [assembledFocus]
    siblings := assembled_focus_siblings inputs
    acyclicFocus := assembled_focus_acyclic inputs
    direct := assembledDirect inputs
    rootDirect := by simp [assembledDirect]
    directOrTwo := fun _ _ child => assembled_direct_or_two inputs child
    directReach := fun _ _ child => assembled_direct_reach inputs child
    escape := inputs.escape
    rootEscape := inputs.rootEscape
    childlessEscape := inputs.childlessEscape }
end
section
variable {V : Type u}
noncomputable def treeFocusStep {h : V} (tree : RootedParentTree V h)
    (focus : V → Option V) (x : V) (previous : ∀ p, TreeArc tree p x → V) : V := by
  classical
  exact if different : x ≠ h then
    match focus x with
    | some y => y
    | none => previous (tree.parent x) ⟨different, rfl⟩
  else h
end
section
variable {V : Type u}
theorem tree_wellFounded {h : V} (tree : RootedParentTree V h) (vertices : List V) (complete : ∀ w, w ∈ vertices) : WellFounded (TreeArc tree) := by sorry
end
section
variable {V : Type u}
noncomputable def resolveTreeFocus {h : V} (tree : RootedParentTree V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (focus : V → Option V) :
    ResolvedTreeFocus tree focus := by
  classical
  let wf := tree_wellFounded tree vertices complete
  let target := wf.fix (treeFocusStep tree focus)
  have equation : ∀ x, target x = treeFocusStep tree focus x (fun p _ => target p) :=
    fun x => wf.fix_eq (treeFocusStep tree focus) x
  refine { target := target, root := ?_, some := ?_, up := ?_ }
  · rw [equation h]
    simp [treeFocusStep]
  · intro x y different focused
    rw [equation x]
    simp only [treeFocusStep, dif_pos different, focused]
  · intro x different focused
    rw [equation x]
    simp only [treeFocusStep, dif_pos different, focused]
end
section
variable {V : Type u}
noncomputable def compileFlatGrammar {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices) : V → V → Prop :=
  grammarRelation data (resolveTreeFocus data.tree vertices complete data.focus)
end
section
variable {V : Type u}
theorem grammar_everywhere_valid {h : V} (data : FlatGrammarData V h) (vertices : List V) (complete : ∀ v, v ∈ vertices) (resolved : ResolvedTreeFocus data.tree data.focus) : ∀
    root, T1T2Collapse (grammarRelation data resolved) root := by sorry
end
section
variable {V : Type u}
theorem grammar_flat {h : V} (data : FlatGrammarData V h) (vertices : List V) (complete : ∀ v, v ∈ vertices) (resolved : ResolvedTreeFocus data.tree data.focus) : Acyclic
    (deleteVertex (grammarRelation data resolved) h) := by sorry
end
section
variable {V : Type u}
theorem grammar_loopless {h x : V} (data : FlatGrammarData V h) (vertices : List V) (complete : ∀ v, v ∈ vertices) (resolved : ResolvedTreeFocus data.tree data.focus) : ¬
    grammarRelation data resolved x x := by sorry
end
section
variable {V : Type u}
theorem grammar_strong {h : V} (data : FlatGrammarData V h) (vertices : List V) (complete : ∀ v, v ∈ vertices) (resolved : ResolvedTreeFocus data.tree data.focus) : Strong
    (grammarRelation data resolved) := by sorry
end
section
variable {V : Type u}
noncomputable def grammarToFlatGraph {h : V} (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (data : FlatGrammarData V h) : ValidFlatGraph V h :=
  ⟨compileFlatGrammar data vertices complete,
    grammar_strong data vertices complete _, grammar_flat data vertices complete _,
    (fun _ => grammar_loopless data vertices complete _), grammar_everywhere_valid data vertices complete _⟩
end
section
variable {V : Type u}
def discreteFocusForest (V : Type u) : RootedFocusForest V :=
  ⟨fun _ => none, fun _ _ edge _ => by cases edge⟩
end
section
variable {V : Type u}
def discreteFocusDirect (V : Type u) : ForestDirectSet (discreteFocusForest V) :=
  ⟨fun _ => True, fun _ => Or.inl True.intro⟩
end
section
variable {V : Type u}
def discreteFocusAssembly (V : Type u) : FocusAssembly V :=
  ⟨⟨discreteFocusForest V, discreteFocusDirect V⟩, fun v => ⟨v, True.intro, .refl⟩⟩
end
section
variable {V : Type u}
def starParentTree (h : V) : RootedParentTree V h where
  parent := fun _ => h
  root := rfl
  acyclic := by
    intro a b edge back
    have aNotRoot : a ≠ h := by
      cases back with
      | refl => exact edge.1
      | tail _ last => exact last.1
    exact aNotRoot edge.2
  flow := by
    intro v
    classical
    by_cases root : v = h
    · exact root.symm ▸ Reach.refl
    · exact reach_edge ⟨root, rfl⟩
end
section
variable {V : Type u}
def starTreeLocals (h : V) : TreeLocalData (starParentTree h) where
  assemblies := fun p => discreteFocusAssembly (SiblingVertex (starParentTree h) p)
  escape := fun v => v ≠ h
  rootEscape := fun absent => absent rfl
  childlessEscape := fun _ different _ => different
end
section
variable {V : Type u}
noncomputable def starFlatGraph (listing : FiniteListing V) (h : V) : ValidFlatGraph V h :=
  grammarToFlatGraph listing.elements listing.complete (assembleTreeGrammar (starTreeLocals h))
end
section
variable {C : Type u}
noncomputable def markedTowerFiniteEntryShapeLevel (vertices : FiniteListing C)
    (shape : MarkedTowerFiniteEntryShape C) : MarkedTowerFiniteEntryLevel C :=
  let graph := starFlatGraph (subtypeListing vertices (fun a => shape.fst.val a=a)) shape.snd.val
  ⟨shape.fst,shape.snd.val,flatToStrongRootedGraph graph,graph.property.2.1,shape.snd.property⟩
end
section
variable {C : Type u}
noncomputable def markedTowerFiniteEntryShapeFrame (vertices : FiniteListing C)
    (shape : MarkedTowerFiniteEntryShape C) : MarkedTowerPhysicalLevelFrame C :=
  markedTowerFiniteEntryLevelFrame vertices (markedTowerFiniteEntryShapeLevel vertices shape)
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks none)
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
noncomputable def markedTowerFiniteRootCellShootersListing (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :=
  subtypeListing (subtypeListing vertices (fun a => frame.owner a=q))
    (fun a => markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none)
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
noncomputable def markedTowerFiniteReturnedNonReturnTargetsListing (q : frame.quotient) :=
  subtypeListing frame.vertices (fun r => ret.map frame.owner≠some r ∧ outer.val q r)
end
section
variable {X R : Type u}
abbrev MarkedTowerRoutedShooterData (targets : FiniteListing R) (pool : FiniteListing X)
    (depth : Nat) (flag : Bool) :=
  {data : (X → Fin (depth+1)) × (X → R → Prop) //
    ((∃ a,data.1 a≠Fin.last depth) ↔ flag=true) ∧
    (∀ r,∃ a,data.2 a r) ∧ (∀ a,data.1 a=Fin.last depth → ∃ r,data.2 a r)}
end
section
variable {X R : Type u}
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
variable (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) (depth : Nat)
noncomputable def markedTowerFiniteRoutedCellDataToSplit
    (data : MarkedTowerRoutedShooterData (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
      (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q)) :
    MarkedTowerFiniteReturnedFatSplit fuel vertices frame marks ret outer children q fat :=
  ⟨(fun a => data.val.1 a≠Fin.last depth,data.val.2),data.property.1,data.property.2.1,
    fun a mandatory => data.property.2.2 a (Classical.not_not.mp mandatory)⟩
end
section
variable {X R : Type u}
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
variable (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) (depth : Nat)
noncomputable def markedTowerFiniteRoutedCellSourcesDataLabels :
    LabelIso (MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q fat depth)
      (MarkedTowerRoutedShooterData (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
        (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
        (levelActualReturnShot outer.val (ret.map frame.owner) q)) where
  forward source :=
    let split := (markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat).forward source.val.1
    ⟨(source.val.2,split.val.2),
      (Iff.trans ⟨fun ⟨a,hit⟩ => ⟨a,(source.property a).mp hit⟩,
        fun ⟨a,hit⟩ => ⟨a,(source.property a).mpr hit⟩⟩ split.property.1),
      split.property.2.1,fun a last => split.property.2.2 a
        (fun inherited => (source.property a).mpr inherited last)⟩
  backward data :=
    let labels := markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat
    let split := markedTowerFiniteRoutedCellDataToSplit fuel vertices frame marks ret outer children q fat depth data
    ⟨(labels.backward split,data.val.1),by
      intro a
      have recovered := congrArg (fun s => s.val.1 a) (labels.right_inverse split)
      change data.val.1 a≠Fin.last depth ↔ (labels.forward (labels.backward split)).val.1 a
      rw [recovered]
      rfl⟩
  left_inverse := by
    intro source
    apply Subtype.ext
    apply Prod.ext
    · let labels := markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat
      change labels.backward _=source.val.1
      let data : MarkedTowerRoutedShooterData (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
          (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
          (levelActualReturnShot outer.val (ret.map frame.owner) q) :=
        ⟨(source.val.2,(labels.forward source.val.1).val.2),
          (Iff.trans ⟨fun ⟨a,hit⟩ => ⟨a,(source.property a).mp hit⟩,
            fun ⟨a,hit⟩ => ⟨a,(source.property a).mpr hit⟩⟩ (labels.forward source.val.1).property.1),
          (labels.forward source.val.1).property.2.1,fun a last => (labels.forward source.val.1).property.2.2 a
            (fun inherited => (source.property a).mpr inherited last)⟩
      have same : markedTowerFiniteRoutedCellDataToSplit fuel vertices frame marks ret outer children q fat depth
          data=labels.forward source.val.1 := by
        apply Subtype.ext
        apply Prod.ext
        · exact funext (fun a => propext (source.property a))
        · rfl
      rw [same,labels.left_inverse]
    · rfl
  right_inverse := by
    intro data
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · let labels := markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat
      exact congrArg (fun split => split.val.2) (labels.right_inverse
        (markedTowerFiniteRoutedCellDataToSplit fuel vertices frame marks ret outer children q fat depth data))
end
section
variable {X R : Type u}
abbrev MarkedTowerRoutedShooterTag (pool : FiniteListing X) (depth : Nat) (flag : Bool) :=
  {tag : X → Fin (depth+1) // (∃ a,tag a≠Fin.last depth) ↔ flag=true}
end
section
variable {X R : Type u}
abbrev MarkedTowerRoutedShooterPlacements (targets : FiniteListing R) (pool : FiniteListing X)
    (depth : Nat) (flag : Bool) :=
  Sigma (fun tag : MarkedTowerRoutedShooterTag pool depth flag =>
    ExitLiftEdges R X (fun a => tag.val a=Fin.last depth))
end
section
variable {X R : Type u}
noncomputable def markedTowerRoutedShooterDataPlacementLabels
    (targets : FiniteListing R) (pool : FiniteListing X) (depth : Nat) (flag : Bool) :
    LabelIso (MarkedTowerRoutedShooterData targets pool depth flag)
      (MarkedTowerRoutedShooterPlacements targets pool depth flag) where
  forward data := ⟨⟨data.val.1,data.property.1⟩,⟨data.val.2,data.property.2⟩⟩
  backward data := ⟨(data.fst.val,data.snd.val),data.fst.property,data.snd.property⟩
  left_inverse := by intro data; apply Subtype.ext; rfl
  right_inverse := by rintro ⟨⟨tag,presence⟩,⟨edges,covered,mandatory⟩⟩; rfl
end
section
variable {X R : Type u}
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
variable (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) (depth : Nat)
noncomputable def markedTowerFiniteRoutedCellSourcePlacementLabels :=
  (markedTowerFiniteRoutedCellSourcesDataLabels fuel vertices frame marks ret outer children q fat depth).trans
    (markedTowerRoutedShooterDataPlacementLabels (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
      (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q))
end
section
variable {C : Type u}
abbrev MarkedTowerFiniteNativeShape (vertices : FiniteListing C)
    (header : C) (marks : C → Prop) (ret : Option C) :=
  {shape : MarkedTowerFiniteEntryShape C //
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    frame.entry frame.root=header ∧
      LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
        (markedTowerPhysicalChildSlots frame) (ret.map frame.owner)}
end
section
variable {C : Type u}
abbrev MarkedTowerFiniteCompatibleRecursiveNodes (fuel : Nat) (vertices : FiniteListing C)
    (header : C) (marks : C → Prop) (ret : Option C) :=
  Sigma (fun shape : MarkedTowerFiniteNativeShape vertices header marks ret =>
    {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val) marks ret //
      MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices
        (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks ret node})
end
section
variable {C : Type u}
noncomputable def markedTowerFiniteCompatibleRecursiveNodeDecode
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C)
    (node : MarkedTowerFiniteCompatibleRecursiveNodes fuel vertices header marks ret) :=
  markedTowerFiniteNativePhysicalContentsDecode fuel vertices (markedTowerFiniteEntryShapeFrame vertices node.fst.val) marks ret
    (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices (markedTowerFiniteEntryShapeFrame vertices node.fst.val) marks ret node.snd.val)
end
section
variable {C : Type u}
theorem marked_tower_original_ENTIRE_ALL_returned_nodes_finite_recursive_native_coverage
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) (node : OriginalTowerReturnNode state) :
    let parent := node.returnState state
    ∃ recovered : MarkedTowerFiniteCompatibleRecursiveNodes (2*parent.vertices.elements.length)
        parent.vertices parent.header parent.marks (some none),
      markedTowerPhysicalTreeRelation (markedTowerFiniteCompatibleRecursiveNodeDecode _ parent.vertices parent.header parent.marks (some none) recovered)=parent.relation := by sorry
end
section
variable {C : Type u}
noncomputable def markedTowerOriginalAncestorFiniteRecursiveRecovery
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :=
  Classical.choose (marked_tower_original_ENTIRE_ALL_returned_nodes_finite_recursive_native_coverage
    state loopless accepted (markedTowerOriginalAncestorNode state d ancestor positive))
end
section
variable {C : Type u}
theorem marked_tower_original_ancestor_ENTIRE_finite_recursive_recovery_actual_graph
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    markedTowerPhysicalTreeRelation (markedTowerFiniteCompatibleRecursiveNodeDecode _ parent.vertices parent.header parent.marks (some none)
      (markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive))=parent.relation := by sorry
end
section

noncomputable def towerAncestorPhysicalChildren (state : MarkedStrongState.{u}) (d : Nat)
    (frame : TowerPhysicalAncestorFrame state (d + 1)) : FiniteListing {a // frame.region (d + 1) a} :=
  subtypeListing state.vertices _
end
section

noncomputable def towerAncestorHistogram (state : MarkedStrongState.{u}) (d : Nat)
    (frame : TowerPhysicalAncestorFrame state (d + 1)) (i : Fin (d + 1)) : Nat :=
  selectionSize (towerAncestorPhysicalChildren state d frame).elements
    (fun a => towerPhysicalMinimumExit state frame a.val = some i)
end
section
variable {X R : Type u}
theorem marked_tower_original_ancestor_ENTIRE_actual_routed_source_FULL_histogram_and_edges
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    let node := recovered.snd
    let fuel := 2*parent.vertices.elements.length
    let same := marked_tower_original_ancestor_ENTIRE_finite_recursive_recovery_actual_graph state loopless accepted d ancestor positive
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    let q := markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame
    ∀ fat : MarkedTowerPhysicalCellFat frame q,
      let routed := markedTowerFiniteAncestorChosenChildRoutedSources state d ancestor positive fuel frame node same fat
      let labels := markedTowerFiniteRoutedCellSourcePlacementLabels fuel parent.vertices frame parent.marks (some none)
        contents.fst contents.snd.fst.val q fat d
      let placement := labels.forward routed
      labels.backward placement=routed ∧
      (∀ independent,labels.forward (labels.backward independent)=independent) ∧
      (fun i => (colorPopulationVector (markedTowerFiniteRootCellShootersListing fuel parent.vertices frame parent.marks
        contents.snd.fst.val q fat) placement.fst.val i).val)=towerAncestorHistogram state d ancestor ∧
      (∀ a r,placement.snd.val a r ↔ (contents.snd.snd q).val a.val ⟨r.val,r.property.2⟩) := by sorry
end
section
variable {C : Type u}
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
abbrev MarkedTowerFiniteNativeChildIndexing :=
  LabelIso (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
    {q : frame.quotient // markedTowerPhysicalChildSlots frame q}
end
section

abbrev LevelBoundedDegreeShot (k : Nat) := Fin (k + 1) × Bool
end
section

abbrev LevelChildDegreeWord (parentSize chi : Nat) := Fin chi → LevelBoundedDegreeShot parentSize
end
section
variable {V : Type u} {h : V}
noncomputable def levelActualReturnInDegree (listing : FiniteListing V) (E : V → V → Prop) (ret : Option V) : Nat :=
  match ret with
  | none => 0
  | some r => graphInDegree listing E r
end
section
variable {V : Type u}
theorem level_loopless_full_degree_bound (listing : FiniteListing V) (E : V → V → Prop) (loopless : Loopless E) (point : V) : bipartiteOutDegree listing E point ≤
    listing.elements.length - 1 := by sorry
end
section
variable {V : Type u}
theorem level_loopless_return_indegree_bound (listing : FiniteListing V) (E : V → V → Prop) (loopless : Loopless E) (ret : Option V) : levelActualReturnInDegree listing E ret ≤
    listing.elements.length - 1 := by sorry
end
section
variable {V : Type u}
noncomputable def levelActualNamedChildInputKey (listing : FiniteListing V) {children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {h : V} {seeds : V → Prop} {ret : Option V} (graph : LevelMarkedFlatGraph V h seeds ret) :
    LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children) × Fin (listing.elements.length - 1 + 1) :=
  (fun child =>
    (⟨bipartiteOutDegree listing graph.val (indexing.forward child).val,
      Nat.lt_succ_of_le (level_loopless_full_degree_bound listing graph.val graph.property.loopless _)⟩,
      levelActualReturnShot graph.val ret (indexing.forward child).val),
    ⟨levelActualReturnInDegree listing graph.val ret,
      Nat.lt_succ_of_le (level_loopless_return_indegree_bound listing graph.val graph.property.loopless ret)⟩)
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
noncomputable def markedTowerFiniteReturnedSourceTargetsListing (q : frame.quotient) :=
  subtypeListing frame.vertices (fun r => outer.val q r)
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
noncomputable def markedTowerFiniteReturnedCellSourcesListing (q : frame.quotient) :
    FiniteListing (MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q) :=
  subtypeListing (generalPiListing (subtypeListing vertices (fun a => frame.owner a=q))
    (fun _ => predicateListing (markedTowerFiniteReturnedSourceTargetsListing frame marks ret outer q).elements
      (markedTowerFiniteReturnedSourceTargetsListing frame marks ret outer q).complete)) _
end
section
variable {X R : Type u}
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
variable (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) (depth : Nat)
noncomputable def markedTowerFiniteRoutedCellSourcesListing :=
  subtypeListing (productListing (markedTowerFiniteReturnedCellSourcesListing fuel vertices frame marks ret outer children q)
    (generalPiListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat)
      (fun _ => finListing (depth+1))))
    (fun data => ∀ a,data.2 a≠Fin.last depth ↔
      ((markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat).forward data.1).val.1 a)
end
section
variable {X R : Type u}
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
variable (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) (depth : Nat)
noncomputable def markedTowerFiniteRoutedCellFixedSignatureSourcesListing
    (signature : ColorPopulationVector (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat)
      (Fin (depth+1))) :=
  subtypeListing (markedTowerFiniteRoutedCellSourcesListing fuel vertices frame marks ret outer children q fat depth)
    (fun source => colorPopulationVector (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat)
      source.val.2=signature)
end
section
variable {X R : Type u}
def markedTowerFullExitSignaturePrefix (depth : Nat) (signature : Fin (depth+1) → Nat) : Nat :=
  ((finListing depth).elements.map (fun i => signature i.castSucc)).sum
end
section
variable {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (ret : Option frame.quotient)
variable (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
  (markedTowerPhysicalChildSlots frame) ret)
variable (indexing : LabelIso (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
  {q : frame.quotient // markedTowerPhysicalChildSlots frame q})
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
end
section
variable {I : Type u}
def numericPopulationSequentialCoefficient (total : Nat) (classes : List I) (counts : I → Nat) : Nat :=
  if (classes.map counts).sum = total then numericSequentialMultinomial total (classes.map counts) else 0
end
section

def standaloneSelfcoreLift (t a b : Nat) : Int :=
  IntPrefixSum (t + 1) (fun v =>
    AlternatingSign (t - v) * (Binomial t v : Int) * ((2 ^ (v * a) : Nat) : Int) *
      (((2 ^ v - 1) ^ b : Nat) : Int))
end
section
variable {X R : Type u}
theorem marked_tower_original_ancestor_ENTIRE_original_domain_FULL_histogram_multinomial_source_lift
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    let node := recovered.snd
    let fuel := 2*parent.vertices.elements.length
    let same := marked_tower_original_ancestor_ENTIRE_finite_recursive_recovery_actual_graph state loopless accepted d ancestor positive
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    let q := markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame
    ∀ fat : MarkedTowerPhysicalCellFat frame q,
      let pool := markedTowerFiniteRootCellShootersListing fuel parent.vertices frame parent.marks contents.snd.fst.val q fat
      let signature := colorPopulationVector pool
        (markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node same fat)
      ∀ indexing : MarkedTowerFiniteNativeChildIndexing frame,
        let key := levelActualNamedChildInputKey frame.vertices indexing node.val.fst
        let i := (markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩
        (finiteCardinality ⟨markedTowerFiniteRoutedCellFixedSignatureSourcesListing fuel parent.vertices frame parent.marks
          (some none) contents.fst contents.snd.fst.val q fat d signature⟩ : Int)=
          (numericPopulationSequentialCoefficient pool.elements.length (finListing (d+1)).elements
            (towerAncestorHistogram state d ancestor) : Int) *
          standaloneSelfcoreLift ((key.1 i).1.val-bitValue (key.1 i).2)
            (markedTowerFullExitSignaturePrefix d (towerAncestorHistogram state d ancestor))
            (towerAncestorHistogram state d ancestor (Fin.last d)) := by sorry
end
section
variable {V : Type u} {h : V}
noncomputable def levelActualNonReturnDegree (listing : FiniteListing V) (E : V → V → Prop)
    (ret : Option V) (a : V) : Nat :=
  selectionSize listing.elements (fun b => ret ≠ some b ∧ E a b)
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks none)
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
noncomputable def markedTowerFiniteRootCellScalarLift (q : frame.quotient) : Int :=
  if fat : MarkedTowerPhysicalCellFat frame q then
    standaloneSelfcoreLift (levelActualNonReturnDegree frame.vertices outer.val none q) 0
      (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat).elements.length
  else 1
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks none)
abbrev MarkedTowerFiniteRootSourceTargets (q : frame.quotient) :=
  {r : frame.quotient // outer.val q r}
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks none)
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
abbrev MarkedTowerFiniteRootCellSources (q : frame.quotient) :=
  {sources : SelfcoreTowerCell frame.owner q → MarkedTowerFiniteRootSourceTargets frame marks outer q → Prop //
    (∀ r,∃ a,sources a r) ∧ ∀ fat a,(∃ r,sources a r) ↔
      markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none}
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks none)
noncomputable def markedTowerFiniteRootSourceTargetsListing (q : frame.quotient) :=
  subtypeListing frame.vertices (fun r => outer.val q r)
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks none)
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
noncomputable def markedTowerFiniteRootCellSourcesListing (q : frame.quotient) :
    FiniteListing (MarkedTowerFiniteRootCellSources fuel vertices frame marks outer children q) :=
  subtypeListing (generalPiListing (subtypeListing vertices (fun a => frame.owner a=q))
    (fun _ => predicateListing (markedTowerFiniteRootSourceTargetsListing frame marks outer q).elements
      (markedTowerFiniteRootSourceTargetsListing frame marks outer q).complete)) _
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks none)
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
noncomputable def markedTowerFiniteRootCoveredCellProductListing :=
  generalPiListing frame.vertices (markedTowerFiniteRootCellSourcesListing fuel vertices frame marks outer children)
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks none)
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
theorem marked_tower_finite_root_ENTIRE_ALL_source_scalar_lift_product : (finiteCardinality ⟨markedTowerFiniteRootCoveredCellProductListing fuel vertices frame marks outer
    children⟩ : Int)= (frame.vertices.elements.map (markedTowerFiniteRootCellScalarLift fuel vertices frame marks outer children)).prod := by sorry
end
section

abbrev LevelFiniteRefinedKey (k childBudget : Nat) :=
  LevelBoundedDegreeShot k × ((LevelBoundedDegreeShot k → Fin (childBudget + 1)) × Fin (k + 1))
end
section
variable {V : Type u}
noncomputable def levelActualFullChildKeyHistogram (listing : FiniteListing V) (E : V → V → Prop)
    (ret : Option V) (children : V → Prop) (tag : Nat × Bool) : Nat :=
  selectionSize listing.elements (fun vertex => children vertex ∧
    (bipartiteOutDegree listing E vertex, levelActualReturnShot E ret vertex) = tag)
end
section
variable {V : Type u}
def LevelMarkedFullChildReturnSelection (listing : FiniteListing V) (children : V → Prop) (ret : Option V)
    (wanted : (Nat × Bool) → Nat) (returnIn : Nat) {h : V} {seeds : V → Prop}
    (graph : LevelMarkedFlatGraph V h seeds ret) : Prop :=
  (∀ tag, levelActualFullChildKeyHistogram listing graph.val ret children tag = wanted tag) ∧
    levelActualReturnInDegree listing graph.val ret = returnIn
end
section

def levelFiniteRefinedEntry {k childBudget : Nat} (key : LevelFiniteRefinedKey k childBudget) : Nat × Bool :=
  (key.1.1.val, key.1.2)
end
section

def levelFiniteRefinedHistogram {k childBudget : Nat} (key : LevelFiniteRefinedKey k childBudget) (tag : Nat × Bool) : Nat :=
  if inside : tag.1 ≤ k then (key.2.1 (⟨tag.1, Nat.lt_succ_of_le inside⟩, tag.2)).val else 0
end
section

def levelFiniteRefinedReturn {k childBudget : Nat} (key : LevelFiniteRefinedKey k childBudget) : Nat := key.2.2.val
end
section
variable {V : Type u}
def LevelFullReturnCoordinateInputSelection (listing : FiniteListing V) (h : V) (children : V → Prop) (ret : Option V)
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children))
    {seeds : V → Prop} (graph : LevelMarkedFlatGraph V h seeds ret) : Prop :=
  (bipartiteOutDegree listing graph.val h, levelActualReturnShot graph.val ret h) = levelFiniteRefinedEntry target ∧
    LevelMarkedFullChildReturnSelection listing children ret (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) graph
end
section
variable {A : Type u} {B : A → Type w} {I : Type z}
def computablePiListing [DecidableEq A] (domain : FiniteListing A)
    (fibers : ∀ a, FiniteListing (B a)) (fallback : ∀ a, B a) : FiniteListing (∀ a, B a) where
  elements := piCandidates (fun a => (fibers a).elements) fallback domain.elements
  nodup := piCandidates_nodup _ _ domain.nodup (fun a => (fibers a).nodup)
  complete := by
    intro f
    obtain ⟨g, member, agrees⟩ := piCandidates_cover (fun a => (fibers a).elements)
      fallback (fun a => (fibers a).complete) domain.elements f
    have same : g = f := funext (fun a => agrees a (domain.complete a))
    exact same ▸ member
end
section

def levelBoundedDegreeShotListing (k : Nat) : FiniteListing (LevelBoundedDegreeShot k) :=
  productListing (finListing (k + 1)) boolListing
end
section
variable {R : Type u}
def levelFiniteRefinedKeyExecutableListing (dimension childBudget : Nat) :
    FiniteListing (LevelFiniteRefinedKey dimension childBudget) :=
  productListing (levelBoundedDegreeShotListing dimension)
    (productListing
      (computablePiListing (levelBoundedDegreeShotListing dimension)
        (fun _ => finListing (childBudget + 1)) (fun _ => ⟨0, Nat.zero_lt_succ childBudget⟩))
      (finListing (dimension + 1)))
end
section
variable {V : Type u}
inductive LevelSlotRootColor where
  | mark
  | child
  | filler
end
section
variable {V : Type u}
structure LevelSlotSignature where
  size : Nat
  markCount : Nat
  childCount : Nat
  absorbed : Bool
  rootColor : LevelSlotRootColor
end
section

def levelSlotRootChildFlag : LevelSlotRootColor → Bool
  | .mark => false
  | .child => true
  | .filler => false
end
section

def levelSlotRecursiveChildBudget (signature : LevelSlotSignature) : Nat :=
  signature.childCount - bitValue (levelSlotRootChildFlag signature.rootColor)
end
section

abbrev LevelSlotRecursiveKey (signature : LevelSlotSignature) :=
  LevelFiniteRefinedKey (signature.size - 1) (levelSlotRecursiveChildBudget signature)
end
section

abbrev LevelBoundedSlotSignature (k : Nat) :=
  {signature : LevelSlotSignature // signature.size ≤ k ∧ signature.markCount ≤ k ∧ signature.childCount ≤ k}
end
section

abbrev LevelSlotSignatureWord (k c : Nat) :=
  {word : Fin c → LevelBoundedSlotSignature k //
    ∀ i, 0 < (word i).val.size ∧
      (word i).val.markCount + (word i).val.childCount + bitValue (word i).val.absorbed ≤ (word i).val.size}
end
section
variable {V : Type u}
def levelFiniteFullChildHistogram {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi)
    (tag : LevelBoundedDegreeShot parentSize) : Nat :=
  if feasible : bitValue tag.2 ≤ tag.1.val then
    (key.2.1 (⟨tag.1.val - bitValue tag.2, by have bound := tag.1.isLt; omega⟩, tag.2)).val
  else 0
end
section

def levelFiniteFullReturnCoordinateKey {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) :
    LevelFiniteRefinedKey parentSize chi :=
  (key.1, (fun tag => ⟨levelFiniteFullChildHistogram key tag, by
    unfold levelFiniteFullChildHistogram
    split
    · exact (key.2.1 _).isLt
    · exact Nat.zero_lt_succ chi⟩), key.2.2)
end
section

def levelNativeFullChildReturnCheck (parentSize chi : Nat) (wanted : LevelBoundedDegreeShot parentSize → Nat)
    (returnIn : Nat) (key : LevelFiniteRefinedKey parentSize chi) : Bool :=
  ((levelBoundedDegreeShotListing parentSize).elements.all
    (fun tag => decide (levelFiniteFullChildHistogram key tag = wanted tag))) && decide (key.2.2.val = returnIn)
end
section

def levelNativeFullReturnCoordinateKeyCheck (parentSize chi : Nat) (target key : LevelFiniteRefinedKey parentSize chi) : Bool :=
  decide (key.1 = target.1) && levelNativeFullChildReturnCheck parentSize chi (fun tag => (target.2.1 tag).val) target.2.2.val key
end
section
variable {V : Type u}
def levelSlotRootChoiceCount (color : LevelSlotRootColor) (m x z : Nat) : Nat :=
  match color with
  | .mark => m
  | .child => x
  | .filler => z
end
section
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
variable (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
  (m x z : Nat) (absorbed : Bool) (color : LevelSlotRootColor)
def levelSlotLabelFactor (mu chi phi m x z : Nat) (absorbed present : Bool) (color : LevelSlotRootColor) : Nat :=
  if (!absorbed || present) = true then
    Binomial mu m * Binomial chi x * Binomial phi z * levelSlotRootChoiceCount color m x z
  else 0
end
section
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
def levelSlotMasterLabelFactor (mu chi phi s m x : Nat) (absorbed present : Bool) (color : LevelSlotRootColor) : Nat :=
  if m + x + bitValue absorbed ≤ s then
    levelSlotLabelFactor mu chi phi m x (s - m - x - bitValue absorbed) absorbed present color
  else 0
end
section
variable {V : Type u}
def levelSlotSignatureFiller (signature : LevelSlotSignature) : Nat :=
  signature.size - signature.markCount - signature.childCount - bitValue signature.absorbed
end
section
variable {V : Type u}
def levelSequentialSlotLabelFactor (mu chi phi : Nat) (present : Bool) : List LevelSlotSignature → Nat
  | [] => 1
  | signature :: rest =>
      levelSlotMasterLabelFactor mu chi phi signature.size signature.markCount signature.childCount
        signature.absorbed present signature.rootColor *
      levelSequentialSlotLabelFactor (mu - signature.markCount) (chi - signature.childCount)
        (phi - levelSlotSignatureFiller signature) present rest
end
section
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
def levelOrderedSlotBudgetGuard (mu chi : Nat) (present : Bool)
    (markCounts childCounts : List Nat) (absorbed : List Bool) : Bool :=
  decide (markCounts.sum = mu) && decide (childCounts.sum = chi) &&
    decide ((absorbed.map bitValue).sum ≤ bitValue present)
end
section
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
def levelSlotSignatureBudgetGuard (mu chi : Nat) (present : Bool) (signatures : List LevelSlotSignature) : Bool :=
  levelOrderedSlotBudgetGuard mu chi present (signatures.map LevelSlotSignature.markCount)
    (signatures.map LevelSlotSignature.childCount) (signatures.map LevelSlotSignature.absorbed)
end
section
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
def levelCompleteSlotLabelFactor (mu chi phi : Nat) (present : Bool) (signatures : List LevelSlotSignature) : Nat :=
  if levelSlotSignatureBudgetGuard mu chi present signatures = true then
    levelSequentialSlotLabelFactor mu chi phi present signatures else 0
end
section

abbrev LevelAssemblyFinitePlainKey (cones frees : Nat) := Fin (cones + frees + 1) × Fin (frees + 1) × Bool
end
section

def levelAssemblyFinitePlainKeyListing (cones frees : Nat) : FiniteListing (LevelAssemblyFinitePlainKey cones frees) :=
  productListing (finListing (cones + frees + 1)) (productListing (finListing (frees + 1)) boolListing)
end
section

def levelAssemblyFinitePlainKeyValue {cones frees : Nat} (key : LevelAssemblyFinitePlainKey cones frees) : Nat × Nat × Bool :=
  (key.1.val, key.2.1.val, key.2.2)
end
section

inductive LayerFocusShapeCode where
  | node : List LayerFocusShapeCode → LayerFocusShapeCode
  deriving Repr
end
section

mutual
def layerFocusShapeSize : LayerFocusShapeCode → Nat
  | .node children => 1 + layerFocusShapeChildrenSize children
def layerFocusShapeChildrenSize : List LayerFocusShapeCode → Nat
  | [] => 0
  | child :: children => layerFocusShapeSize child + layerFocusShapeChildrenSize children
end
end
section

def layerFocusShapeChildMultisets : List LayerFocusShapeCode → Nat → List (List LayerFocusShapeCode)
  | [], budget => if budget = 0 then [[]] else []
  | child :: pool, budget =>
    (List.range (budget / layerFocusShapeSize child + 1)).flatMap (fun count =>
      (layerFocusShapeChildMultisets pool (budget - count * layerFocusShapeSize child)).map
        (fun rest => List.replicate count child ++ rest))
end
section

def layerFocusShapePool : Nat → List LayerFocusShapeCode
  | 0 => []
  | size + 1 =>
    let pool := layerFocusShapePool size
    pool ++ (layerFocusShapeChildMultisets pool size).map LayerFocusShapeCode.node
end
section

def layerFocusShapeCodes : Nat → List LayerFocusShapeCode
  | 0 => []
  | size + 1 =>
    (layerFocusShapeChildMultisets (layerFocusShapePool size) size).map LayerFocusShapeCode.node
end
section

mutual
def layerFocusShapeAddresses : LayerFocusShapeCode → List (List Nat)
  | .node children => [] :: layerFocusShapeChildAddresses 0 children
def layerFocusShapeChildAddresses (next : Nat) : List LayerFocusShapeCode → List (List Nat)
  | [] => []
  | child :: children =>
    (layerFocusShapeAddresses child).map (fun path => next :: path) ++
      layerFocusShapeChildAddresses (next + 1) children
end
end
section

def layerFocusShapeNonrootAddresses : LayerFocusShapeCode → List (List Nat)
  | .node children => layerFocusShapeChildAddresses 0 children
end
section

abbrev LayerFocusShapeVertex (code : LayerFocusShapeCode) :=
  {path : List Nat // path ∈ layerFocusShapeNonrootAddresses code}
end
section

def layerFocusShapeTargetedBit (code : LayerFocusShapeCode) (vertex : LayerFocusShapeVertex code) : Bool :=
  (layerFocusShapeNonrootAddresses code).any (fun child => decide (child.dropLast = vertex.val))
end
section

def layerFocusShapeUpBit (code : LayerFocusShapeCode) (vertex : LayerFocusShapeVertex code) : Bool :=
  decide (vertex.val.length = 1)
end
section

def layerFocusShapeClassTag (code : LayerFocusShapeCode) (vertex : LayerFocusShapeVertex code) : Bool × Bool :=
  (layerFocusShapeUpBit code vertex, layerFocusShapeTargetedBit code vertex)
end
section

theorem layer_focus_shape_nonroot_nodup (code : LayerFocusShapeCode) : (layerFocusShapeNonrootAddresses code).Nodup := by sorry
end
section

def layerFocusShapeVertexListing (code : LayerFocusShapeCode) : FiniteListing (LayerFocusShapeVertex code) where
  elements := (layerFocusShapeNonrootAddresses code).attach
  nodup := by
    have mapped : ((layerFocusShapeNonrootAddresses code).attach.map Subtype.val).Nodup := by
      rw [List.attach_map_subtype_val]
      exact layer_focus_shape_nonroot_nodup code
    exact List.Pairwise.of_map Subtype.val
      (fun a b different same => different (congrArg Subtype.val same)) mapped
  complete := List.mem_attach _
end
section

def layerFocusShapeClassPopulation (code : LayerFocusShapeCode) (tag : Bool × Bool) : Nat :=
  ((layerFocusShapeVertexListing code).elements.filter
    (fun vertex => decide (layerFocusShapeClassTag code vertex = tag))).length
end
section
variable {C : Type u}
def layerFocusShapeInsideTargetCount (code : LayerFocusShapeCode) : Nat :=
  layerFocusShapeClassPopulation code (true, true)
end
section
variable {C : Type u}
def layerFocusShapeOutsideTargetCount (code : LayerFocusShapeCode) : Nat :=
  layerFocusShapeClassPopulation code (false, true)
end
section
variable {C : Type u}
structure LayerPlainProductionCacheData (C : Type u) where
  previousCones : C → Bool
  olderCones : C → Bool
  previousPhysical : Nat
  olderPhysical : Bool → Nat
  unplacedPhysical : Nat
  returnStatus : Nat
end
section
variable {C : Type u}
def LayerPlainProductionCacheFirst (cache : LayerPlainProductionCacheData C) : Prop :=
  (∀ c, cache.previousCones c = false ∧ cache.olderCones c = false) ∧
    cache.previousPhysical = 0 ∧ cache.olderPhysical false = 0 ∧
      cache.olderPhysical true = 0 ∧ cache.returnStatus ≠ 2
end
section
variable {C : Type u}
structure LayerPlainProductionCacheValid (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) : Prop where
  disjoint : ∀ c, cache.previousCones c = true → cache.olderCones c = false
  focusOlder : ∀ a c, focus a = some c →
    (cache.previousCones c = true ∨ cache.olderCones c = true) → cache.olderCones a = true
  returnBound : cache.returnStatus ≤ 2
  occupied : LayerPlainProductionCacheFirst cache ∨ (∃ c, cache.previousCones c = true) ∨
    0 < cache.previousPhysical ∨ cache.returnStatus = 2
end
section
variable {C : Type u}
structure LayerPlainProductionMemoEntry (focus : C → Option C) where
  cache : LayerPlainProductionCacheData C
  valid : LayerPlainProductionCacheValid focus cache
  table : FiniteWeightedTable (Nat × Nat × Bool)
end
section
variable {C : Type u}
abbrev LayerPlainProductionMemo (focus : C → Option C) :=
  List (LayerPlainProductionMemoEntry focus)
end
section
variable {C : Type u}
def layerPlainProductionCacheRemaining (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Nat :=
  (cones.elements.filter (fun c => !(cache.previousCones c || cache.olderCones c))).length +
    cache.unplacedPhysical + (if cache.returnStatus = 1 then 1 else 0)
end
section
variable {C : Type u} {A : Type u} {B : Type w}
abbrev LayerPlainProductionDescendingChild (cones : FiniteListing C)
    (focus : C → Option C) (parent : LayerPlainProductionCacheData C) :=
  {data : LayerPlainProductionCacheData C × (Nat × Nat × Bool) //
    LayerPlainProductionCacheValid focus data.fst ∧
      layerPlainProductionCacheRemaining cones data.fst < layerPlainProductionCacheRemaining cones parent}
end
section
variable {C : Type u} {F : Type w}
def layerPlainKeyShift (offset key : Nat × Nat × Bool) : Nat × Nat × Bool :=
  (offset.fst + key.fst, offset.snd.fst + key.snd.fst, offset.snd.snd || key.snd.snd)
end
section
variable {K : Type u} {J : Type w}
def weightedTableScale (coefficient : Int) (table : FiniteWeightedTable K) : FiniteWeightedTable K :=
  table.map (fun entry => (entry.fst, coefficient * entry.snd))
end
section
variable {C : Type u}
def layerPlainProductionChildRequests (cones : FiniteListing C)
    (focus : C → Option C) (parent : LayerPlainProductionCacheData C)
    (query : LayerPlainProductionDescendingChild cones focus parent →
      LayerPlainProductionMemo focus → FiniteWeightedTable (Nat × Nat × Bool) × LayerPlainProductionMemo focus) :
    FiniteWeightedTable (LayerPlainProductionDescendingChild cones focus parent) →
      LayerPlainProductionMemo focus →
        FiniteWeightedTable (Nat × Nat × Bool) × LayerPlainProductionMemo focus
  | [], memo => ([], memo)
  | entry :: rest, memo =>
      let queried := query entry.fst memo
      let suffix := layerPlainProductionChildRequests cones focus parent query rest queried.snd
      (weightedTableScale entry.snd (weightedTablePushforward (layerPlainKeyShift entry.fst.val.snd) queried.fst) ++
        suffix.fst, suffix.snd)
end
section
variable {C : Type u} {A : Type u} {B : Type w}
structure LayerPlainProductionCacheKey where
  previousMask : List Bool
  olderMask : List Bool
  previousPhysical : Nat
  olderZero : Nat
  olderPositive : Nat
  unplacedPhysical : Nat
  returnStatus : Nat
deriving DecidableEq
end
section
variable {C : Type u} {A : Type u} {B : Type w}
def layerPlainProductionEncodeCache (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : LayerPlainProductionCacheKey :=
  ⟨cones.elements.map cache.previousCones, cones.elements.map cache.olderCones,
    cache.previousPhysical, cache.olderPhysical false, cache.olderPhysical true,
    cache.unplacedPhysical, cache.returnStatus⟩
end
section
variable {C : Type u} {A : Type u} {B : Type w}
theorem layer_plain_encode_cache_injective (cones : FiniteListing C) (first second : LayerPlainProductionCacheData C) (same : layerPlainProductionEncodeCache cones first =
    layerPlainProductionEncodeCache cones second) : first = second := by sorry
end
section
variable {C : Type u} {A : Type u} {B : Type w}
def layerPlainProductionCacheDecidableEq (cones : FiniteListing C) :
    DecidableEq (LayerPlainProductionCacheData C) := fun first second =>
  if same : layerPlainProductionEncodeCache cones first = layerPlainProductionEncodeCache cones second then
    isTrue (layer_plain_encode_cache_injective cones first second same)
  else isFalse (fun equal => same (congrArg (layerPlainProductionEncodeCache cones) equal))
end
section
variable {C : Type u} {A : Type u} {B : Type w}
def layerPlainProductionDescendingChildDecidableEq (cones : FiniteListing C)
    (focus : C → Option C) (parent : LayerPlainProductionCacheData C) :
    DecidableEq (LayerPlainProductionDescendingChild cones focus parent) := by
  letI := layerPlainProductionCacheDecidableEq cones
  infer_instance
end
section
variable {C : Type u} {F : Type}
abbrev LayerPlainProductionRawRecord (cache : LayerPlainProductionCacheData C) :=
  ((C → Bool) × Bool) × Fin (cache.unplacedPhysical + 1)
end
section
variable {C : Type u}
def layerPlainProductionCacheFirstCheck (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Bool :=
  cones.elements.all (fun c => decide (cache.previousCones c = false ∧ cache.olderCones c = false)) &&
    decide (cache.previousPhysical = 0 ∧ cache.olderPhysical false = 0 ∧
      cache.olderPhysical true = 0 ∧ cache.returnStatus ≠ 2)
end
section
variable {C : Type u} {F : Type w}
def layerPlainProductionForcedPreviousCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (target : C) : Bool :=
  cones.elements.any (fun a => decide (focus a = some target) && cache.previousCones a)
end
section
variable {C : Type u}
def layerPlainProductionUnfedRecordCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache) : Bool :=
  decide (record.snd.val = 0) && !record.fst.snd &&
    cones.elements.all (fun c => !record.fst.fst c ||
      layerPlainProductionForcedPreviousCheck cones focus cache c)
end
section
variable {C : Type u}
def layerPlainProductionFedRecordCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache) : Bool :=
  layerPlainProductionCacheFirstCheck cones cache ||
    decide (0 < cache.previousPhysical) ||
    layerPlainProductionUnfedRecordCheck cones focus cache record
end
section
variable {C : Type u} {F : Type}
def layerPlainProductionSelectionCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) : Bool :=
  (cones.elements.all (fun c => decide (chosen c = true →
    cache.previousCones c = false ∧ cache.olderCones c = false))) &&
  ((cones.elements.all (fun a => cones.elements.all (fun c =>
    decide (focus a = some c → chosen c = true →
      cache.previousCones a = true ∨ cache.olderCones a = true)))) &&
  (decide (pickedReturn = true → cache.returnStatus = 1) &&
  (decide (fresh ≤ cache.unplacedPhysical) &&
    (cones.elements.any chosen || (pickedReturn || decide (0 < fresh))))))
end
section
variable {C : Type u} {F : Type}
def layerPlainProductionRecordCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache) : Bool :=
  layerPlainProductionSelectionCheck cones focus cache record.fst.fst record.snd.val record.fst.snd
end
section
variable {C : Type u} {F : Type}
abbrev LayerPlainProductionRecord [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) :=
  {record : LayerPlainProductionRawRecord cache // layerPlainProductionRecordCheck cones focus cache record = true}
end
section
variable {C : Type u} {F : Type}
structure LayerPlainProductionSelectionSpec (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) : Prop where
  conesUnplaced : ∀ c, chosen c = true → cache.previousCones c = false ∧ cache.olderCones c = false
  conesReady : ∀ a c, focus a = some c → chosen c = true →
    cache.previousCones a = true ∨ cache.olderCones a = true
  returnPending : pickedReturn = true → cache.returnStatus = 1
  freshBound : fresh ≤ cache.unplacedPhysical
  nonempty : (∃ c, chosen c = true) ∨ pickedReturn = true ∨ 0 < fresh
end
section
variable {C : Type u} {F : Type w}
structure LayerPlainRegimeSummary where
  previousTargets : Nat
  olderTargets : Nat
  previousReturn : Bool
  olderReturn : Bool
  direct : Nat
  returnDirect : Nat
  deriving DecidableEq
end
section
variable {C : Type u}
abbrev LayerPlainProductionClassKey := List (Bool × Nat) × Nat
end
section
variable {C : Type u} {F : Type}
def layerPlainProductionClassList (counts : Bool → Nat) : List (Bool × Nat) :=
  (if counts false = 0 then [] else [(false, counts false)]) ++
    (if counts true = 0 then [] else [(true, counts true)])
end
section
variable {C : Type u} {F : Type}
def layerPlainProductionClassLookup (classes : List (Bool × Nat)) (positive : Bool) : Nat :=
  (classes.map (fun entry => if entry.fst = positive then entry.snd else 0)).sum
end
section
variable {C : Type u} {F : Type}
def layerPlainProductionMergeClasses (first second : List (Bool × Nat)) : List (Bool × Nat) :=
  layerPlainProductionClassList (fun positive =>
    layerPlainProductionClassLookup first positive + layerPlainProductionClassLookup second positive)
end
section
variable {C : Type u}
def layerPlainProductionBothClassKey (previous older : LayerPlainProductionClassKey) :
    LayerPlainProductionClassKey :=
  (layerPlainProductionMergeClasses previous.fst older.fst, previous.snd + older.snd)
end
section
variable {I : Type u}
abbrev NumericPopulationVector (total : Nat) (I : Type u) := I → Fin (total + 1)
end
section
variable {I : Type u}
abbrev NumericPopulationRow (total : Nat) (classes : FiniteListing I) :=
  {counts : NumericPopulationVector total I //
    (classes.elements.map (fun i => (counts i).val)).sum = total}
end
section
variable {C : Type u} {F : Type w}
def layerNumericPlainCellCoefficient (targets : Nat) (oldClass eligible : Bool) (cell : Bool × Bool) : Nat :=
  if cell.snd = true → eligible = true then
    (if oldClass then (if cell.fst then 2 ^ targets else 0)
      else (if cell.fst then 2 ^ targets - 1 else 1))
  else 0
end
section

abbrev LayerPlainProductionCell (targets : Nat) (oldClass eligible : Bool) :=
  {cell : Bool × Bool // layerNumericPlainCellCoefficient targets oldClass eligible cell ≠ 0}
end
section

def layerPlainProductionCells (targets : Nat) (oldClass eligible : Bool) : List (Bool × Bool) :=
  let oneReturn (bit : Bool) :=
    if oldClass then [(true, bit)]
    else [(false, bit)] ++ if targets = 0 then [] else [(true, bit)]
  oneReturn false ++ if eligible then oneReturn true else []
end
section

theorem layer_plain_production_cells_nodup (targets : Nat) (oldClass eligible : Bool) : (layerPlainProductionCells targets oldClass eligible).Nodup := by sorry
end
section

theorem layer_plain_production_cells_support (targets : Nat) (oldClass eligible : Bool) (cell : Bool × Bool) : cell ∈ layerPlainProductionCells targets oldClass eligible ↔
    layerNumericPlainCellCoefficient targets oldClass eligible cell ≠ 0 := by sorry
end
section

def layerPlainProductionCellListing (targets : Nat) (oldClass eligible : Bool) :
    FiniteListing (LayerPlainProductionCell targets oldClass eligible) where
  elements := (layerPlainProductionCells targets oldClass eligible).attach.map (fun cell =>
    ⟨cell.val, (layer_plain_production_cells_support targets oldClass eligible cell.val).mp cell.property⟩)
  nodup := by
    have attached : (layerPlainProductionCells targets oldClass eligible).attach.Nodup := by
      have mapped : ((layerPlainProductionCells targets oldClass eligible).attach.map Subtype.val).Nodup := by
        rw [List.attach_map_subtype_val]
        exact layer_plain_production_cells_nodup targets oldClass eligible
      exact List.Pairwise.of_map Subtype.val (fun first second different same =>
        different (congrArg Subtype.val same)) mapped
    apply List.Pairwise.map _ _ attached
    intro first second different same
    apply different
    exact Subtype.ext (congrArg (fun cell : LayerPlainProductionCell targets oldClass eligible => cell.val) same)
  complete cell := by
    have member := (layer_plain_production_cells_support targets oldClass eligible cell.val).mpr cell.property
    exact List.mem_map.mpr ⟨⟨cell.val, member⟩, List.mem_attach _ _, Subtype.ext rfl⟩
end
section

abbrev LayerPlainPrunedRow (total targets : Nat) (oldClass eligible : Bool) :=
  NumericPopulationRow total (layerPlainProductionCellListing targets oldClass eligible)
end
section
variable {C : Type u}
abbrev LayerPlainProductionClassRows (populations : Bool → Nat) (targets : Nat) (eligible : Bool) :=
  ∀ positive : Bool, LayerPlainPrunedRow (populations positive) targets positive eligible
end
section
variable {C : Type u}
abbrev LayerPlainProductionBothRows (previous older : Bool → Nat) (previousTargets olderTargets : Nat)
    (previousReturn olderReturn : Bool) :=
  LayerPlainProductionClassRows previous previousTargets previousReturn ×
    LayerPlainProductionClassRows older olderTargets olderReturn
end
section

def layerPlainProductionFirstCell (targets : Nat) (oldClass eligible : Bool) :
    LayerPlainProductionCell targets oldClass eligible :=
  ⟨(oldClass, false), by
    cases oldClass <;> simp [layerNumericPlainCellCoefficient]
    ⟩
end
section
variable {A : Type u} {B : Type w}
theorem sum_map_single_weight [DecidableEq A] {labels : List A} (nodup : labels.Nodup) (a : A) (member : a ∈ labels) (weight : Nat) : (labels.map (fun b => if b = a then weight
    else 0)).sum = weight := by sorry
end
section

def layerPlainPrunedRowFallback (total targets : Nat) (oldClass eligible : Bool) :
    LayerPlainPrunedRow total targets oldClass eligible :=
  ⟨fun cell => ⟨if cell = layerPlainProductionFirstCell targets oldClass eligible then total else 0,
    by split <;> omega⟩, by
    change ((layerPlainProductionCellListing targets oldClass eligible).elements.map
      (fun cell => if cell = layerPlainProductionFirstCell targets oldClass eligible then total else 0)).sum = total
    exact sum_map_single_weight (layerPlainProductionCellListing targets oldClass eligible).nodup
      (layerPlainProductionFirstCell targets oldClass eligible)
      ((layerPlainProductionCellListing targets oldClass eligible).complete _) total⟩
end
section
variable {I : Type u}
abbrev NumericCompositionRow (total : Nat) (classes : FiniteListing I) :=
  {parts : List Nat // parts ∈ numericWeakCompositions classes.elements.length total}
end
section

theorem numeric_weak_compositions_mem (arity total : Nat) (row : List Nat) : row ∈ numericWeakCompositions arity total ↔ row.length = arity ∧ row.sum = total := by sorry
end
section
variable {I : Type u}
def numericCompositionVector [DecidableEq I] (total : Nat) (classes : FiniteListing I)
    (row : NumericCompositionRow total classes) : NumericPopulationVector total I := fun i =>
  let bound : classes.elements.idxOf i < row.val.length := by
    rw [((numeric_weak_compositions_mem classes.elements.length total row.val).mp row.property).1]
    exact List.idxOf_lt_length_of_mem (classes.complete i)
  ⟨row.val[classes.elements.idxOf i]'bound, by
    have member : row.val[classes.elements.idxOf i]'bound ∈ row.val := List.getElem_mem bound
    have below := nat_member_le_list_sum member
    rw [((numeric_weak_compositions_mem classes.elements.length total row.val).mp row.property).2] at below
    omega⟩
end
section
variable {I : Type u}
theorem numeric_composition_vector_parts [DecidableEq I] (total : Nat) (classes : FiniteListing I) (row : NumericCompositionRow total classes) : (classes.elements.map (fun i =>
    (numericCompositionVector total classes row i).val)) = row.val := by sorry
end
section
variable {I : Type u}
def numericCompositionPopulation [DecidableEq I] (total : Nat) (classes : FiniteListing I)
    (row : NumericCompositionRow total classes) : NumericPopulationRow total classes :=
  ⟨numericCompositionVector total classes row, by
    rw [numeric_composition_vector_parts]
    exact ((numeric_weak_compositions_mem classes.elements.length total row.val).mp row.property).2⟩
end
section

theorem numeric_weak_compositions_nodup (arity total : Nat) : (numericWeakCompositions arity total).Nodup := by sorry
end
section
variable {I : Type u}
def numericCompositionRowListing (total : Nat) (classes : FiniteListing I) :
    FiniteListing (NumericCompositionRow total classes) where
  elements := (numericWeakCompositions classes.elements.length total).attach
  nodup := by
    have mapped : ((numericWeakCompositions classes.elements.length total).attach.map Subtype.val).Nodup := by
      rw [List.attach_map_subtype_val]
      exact numeric_weak_compositions_nodup classes.elements.length total
    exact List.Pairwise.of_map Subtype.val (fun first second different same =>
      different (congrArg Subtype.val same)) mapped
  complete := List.mem_attach _
end
section
variable {I : Type u}
def numericPopulationParts (total : Nat) (classes : FiniteListing I)
    (counts : NumericPopulationRow total classes) : NumericCompositionRow total classes :=
  ⟨classes.elements.map (fun i => (counts.val i).val),
    (numeric_weak_compositions_mem classes.elements.length total _).mpr
      ⟨List.length_map (fun i => (counts.val i).val), counts.property⟩⟩
end
section
variable {I : Type u}
theorem numeric_composition_population_inverse [DecidableEq I] (total : Nat) (classes : FiniteListing I) (row : NumericCompositionRow total classes) : numericPopulationParts total
    classes (numericCompositionPopulation total classes row) = row := by sorry
end
section
variable {I : Type u}
theorem numeric_population_parts_inverse [DecidableEq I] (total : Nat) (classes : FiniteListing I) (counts : NumericPopulationRow total classes) : numericCompositionPopulation
    total classes (numericPopulationParts total classes counts) = counts := by sorry
end
section
variable {I : Type u}
def numericPopulationRowListing [DecidableEq I] (total : Nat) (classes : FiniteListing I) :
    FiniteListing (NumericPopulationRow total classes) where
  elements := (numericCompositionRowListing total classes).elements.map (numericCompositionPopulation total classes)
  nodup := by
    apply List.Pairwise.map (numericCompositionPopulation total classes) _ (numericCompositionRowListing total classes).nodup
    intro first second different same
    apply different
    have decoded := congrArg (numericPopulationParts total classes) same
    rw [numeric_composition_population_inverse, numeric_composition_population_inverse] at decoded
    exact decoded
  complete counts := List.mem_map.mpr ⟨numericPopulationParts total classes counts,
    (numericCompositionRowListing total classes).complete _, numeric_population_parts_inverse total classes counts⟩
end
section
variable {C : Type u}
def layerPlainProductionClassRowsListing (populations : Bool → Nat) (targets : Nat) (eligible : Bool) :
    FiniteListing (LayerPlainProductionClassRows populations targets eligible) :=
  computablePiListing boolListing
    (fun positive => numericPopulationRowListing (populations positive)
      (layerPlainProductionCellListing targets positive eligible))
    (fun positive => layerPlainPrunedRowFallback (populations positive) targets positive eligible)
end
section
variable {C : Type u}
def layerPlainProductionBothRowsListing (previous older : Bool → Nat) (previousTargets olderTargets : Nat)
    (previousReturn olderReturn : Bool) :
    FiniteListing (LayerPlainProductionBothRows previous older previousTargets olderTargets previousReturn olderReturn) :=
  productListing (layerPlainProductionClassRowsListing previous previousTargets previousReturn)
    (layerPlainProductionClassRowsListing older olderTargets olderReturn)
end
section

def layerPlainPrunedRowCoefficient (total targets : Nat) (oldClass eligible : Bool)
    (row : LayerPlainPrunedRow total targets oldClass eligible) : Nat :=
  numericSequentialMultinomial total
    (numericPopulationParts total (layerPlainProductionCellListing targets oldClass eligible) row).val *
    ((layerPlainProductionCellListing targets oldClass eligible).elements.map (fun cell =>
      layerNumericPlainCellCoefficient targets oldClass eligible cell.val ^ (row.val cell).val)).prod
end
section
variable {C : Type u}
def layerPlainProductionClassCoefficient (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (rows : LayerPlainProductionClassRows populations targets eligible) : Nat :=
  (boolListing.elements.map (fun positive =>
    layerPlainPrunedRowCoefficient (populations positive) targets positive eligible (rows positive))).prod
end
section

def layerPlainPrunedVector (total targets : Nat) (oldClass eligible : Bool)
    (row : LayerPlainPrunedRow total targets oldClass eligible) : NumericPopulationVector total (Bool × Bool) :=
  fun cell => if hit : cell ∈ layerPlainProductionCells targets oldClass eligible then
    row.val ⟨cell, (layer_plain_production_cells_support targets oldClass eligible cell).mp hit⟩
  else ⟨0, Nat.zero_lt_succ total⟩
end
section
variable {C : Type u}
def layerPlainProductionClassRowCount (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (rows : LayerPlainProductionClassRows populations targets eligible) (oldPositive : Bool)
    (cell : Bool × Bool) : Nat :=
  (layerPlainPrunedVector (populations oldPositive) targets oldPositive eligible (rows oldPositive) cell).val
end
section
variable {C : Type u}
def layerPlainProductionClassOutput (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (rows : LayerPlainProductionClassRows populations targets eligible) (positive : Bool) : Nat :=
  layerPlainProductionClassRowCount populations targets eligible rows false (positive, false) +
    layerPlainProductionClassRowCount populations targets eligible rows false (positive, true) +
    layerPlainProductionClassRowCount populations targets eligible rows true (positive, false) +
    layerPlainProductionClassRowCount populations targets eligible rows true (positive, true)
end
section
variable {C : Type u}
def layerPlainProductionClassReturnIncrement (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (rows : LayerPlainProductionClassRows populations targets eligible) : Nat :=
  layerPlainProductionClassRowCount populations targets eligible rows false (false, true) +
    layerPlainProductionClassRowCount populations targets eligible rows false (true, true) +
    layerPlainProductionClassRowCount populations targets eligible rows true (false, true) +
    layerPlainProductionClassRowCount populations targets eligible rows true (true, true)
end
section
variable {C : Type u}
def layerPlainProductionClassOutputKey (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (rows : LayerPlainProductionClassRows populations targets eligible) : LayerPlainProductionClassKey :=
  (layerPlainProductionClassList (layerPlainProductionClassOutput populations targets eligible rows),
    layerPlainProductionClassReturnIncrement populations targets eligible rows)
end
section
variable {C : Type u}
def layerPlainProductionBothRawTable (previous older : Bool → Nat) (previousTargets olderTargets : Nat)
    (previousReturn olderReturn : Bool) : FiniteWeightedTable LayerPlainProductionClassKey :=
  (layerPlainProductionBothRowsListing previous older previousTargets olderTargets previousReturn olderReturn).elements.map
    (fun rows =>
      (layerPlainProductionBothClassKey
        (layerPlainProductionClassOutputKey previous previousTargets previousReturn rows.fst)
        (layerPlainProductionClassOutputKey older olderTargets olderReturn rows.snd),
        ((layerPlainProductionClassCoefficient previous previousTargets previousReturn rows.fst *
          layerPlainProductionClassCoefficient older olderTargets olderReturn rows.snd : Nat) : Int)))
end
section
variable {C : Type u}
def layerPlainProductionBothTable (previous older : Bool → Nat) (previousTargets olderTargets : Nat)
    (previousReturn olderReturn : Bool) : FiniteWeightedTable LayerPlainProductionClassKey :=
  weightedTableCompact (layerPlainProductionBothRawTable previous older previousTargets olderTargets previousReturn olderReturn)
end
section
variable {C : Type u}
def layerPlainProductionBothCacheTable (cache : LayerPlainProductionCacheData C) (summary : LayerPlainRegimeSummary) :
    FiniteWeightedTable LayerPlainProductionClassKey :=
  layerPlainProductionBothTable (fun positive => if positive then 0 else cache.previousPhysical)
    cache.olderPhysical summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn
end
section
variable {C : Type u} {F : Type}
def layerPlainProductionCacheNext (old : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (merged : Bool → Nat) (returnChosen : Bool) :
    LayerPlainProductionCacheData C where
  previousCones := chosen
  olderCones c := old.previousCones c || old.olderCones c
  previousPhysical := fresh
  olderPhysical := merged
  unplacedPhysical := old.unplacedPhysical - fresh
  returnStatus := if returnChosen then 2 else old.returnStatus
end
section
variable {C : Type u}
def layerPlainProductionClassTransition (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (outcome : LayerPlainProductionClassKey) :
    LayerPlainProductionCacheData C × (Nat × Nat × Bool) :=
  (layerPlainProductionCacheNext cache chosen fresh
    (fun positive => layerPlainProductionClassLookup outcome.fst positive) pickedReturn,
    (summary.direct, outcome.snd, summary.returnDirect != 0))
end
section
variable {C : Type u}
theorem layer_plain_cache_next_decreases (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (merged : Bool
    → Nat) (pickedReturn : Bool) (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn) : layerPlainProductionCacheRemaining cones
    (layerPlainProductionCacheNext cache chosen fresh merged pickedReturn) < layerPlainProductionCacheRemaining cones cache := by sorry
end
section
variable {C : Type u}
theorem layer_plain_class_transition_valid (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) (chosen : C → Bool)
    (fresh : Nat) (pickedReturn : Bool) (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn) (summary : LayerPlainRegimeSummary) (outcome :
    LayerPlainProductionClassKey) : LayerPlainProductionCacheValid focus (layerPlainProductionClassTransition cache chosen fresh pickedReturn summary outcome).fst := by sorry
end
section
variable {C : Type u}
def layerPlainProductionClassChild (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary) (outcome : LayerPlainProductionClassKey) :
    LayerPlainProductionDescendingChild cones focus cache :=
  ⟨layerPlainProductionClassTransition cache chosen fresh pickedReturn summary outcome,
    layer_plain_class_transition_valid focus cache valid chosen fresh pickedReturn legal summary outcome,
    layer_plain_cache_next_decreases cones focus cache chosen fresh
      (fun positive => layerPlainProductionClassLookup outcome.fst positive) pickedReturn legal⟩
end
section
variable {C : Type u}
def layerPlainProductionClassChildTable (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary) :
    FiniteWeightedTable (LayerPlainProductionDescendingChild cones focus cache) :=
  weightedTablePushforward
    (layerPlainProductionClassChild cones focus cache valid chosen fresh pickedReturn legal summary)
    (layerPlainProductionBothCacheTable cache summary)
end
section
variable {C : Type u} {F : Type w}
inductive LayerConePickerKind where
  | plain
  | single
  | late
  deriving DecidableEq
end
section
variable {K : Type u} {J : Type w}
def layerConePickerKindCount (kind : LayerConePickerKind) (kinds : List LayerConePickerKind) : Nat :=
  kinds.countP (fun other => decide (other = kind))
end
section
variable {C : Type u} {F : Type w}
def layerPlainProductionSingletonForcedCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (target : C) : Bool :=
  cones.elements.any (fun c => decide (focus c = some target) &&
    cones.elements.all (fun a => decide (focus a = some target → a = c)))
end
section
variable {C : Type u} {F : Type w}
def layerPlainProductionCacheConeKind [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (target : C) :
    LayerConePickerKind :=
  if layerPlainProductionForcedPreviousCheck cones focus cache target then
    if layerPlainProductionSingletonForcedCheck cones focus target then .single else .plain
  else .late
end
section
variable {C : Type u}
def layerPlainProductionCacheConeKinds [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) :
    List LayerConePickerKind :=
  (cones.elements.filter chosen).map (layerPlainProductionCacheConeKind cones focus cache)
end
section
variable {V : Type u} {R : Type w}
def layerOutgoingCellClasses : FiniteListing (Bool × Bool) :=
  productListing boolListing boolListing
end
section
variable {C : Type u}
def layerPlainProductionFreshRowTable (fresh : Nat) :
    FiniteWeightedTable (NumericPopulationRow fresh layerOutgoingCellClasses) :=
  (numericPopulationRowListing fresh layerOutgoingCellClasses).elements.map (fun row =>
    (row, (numericSequentialMultinomial fresh
      (numericPopulationParts fresh layerOutgoingCellClasses row).val : Int)))
end
section
variable {C : Type u} {F : Type w} {V : Type q}
abbrev LayerFreshPacketCounts := Bool × Bool → Nat
end
section

abbrev LayerConePickerKey := Nat × Nat × Nat
end
section
variable {C : Type u} {F : Type w}
def layerConePickerRegimeKey : LayerIncomingRegime → Nat × Nat × Nat
  | .first => (0, 0, 1)
  | .unconstrained direct => (1, 0, bitValue direct)
  | .pinned direct => (0, 1, bitValue direct)
  | .singleton => (0, 0, 0)
end
section
variable {C : Type u} {F : Type w}
def layerConePickerRegimes : LayerConePickerKind → List LayerIncomingRegime
  | .plain => [.unconstrained false, .unconstrained true]
  | .single => [.unconstrained false, .unconstrained true, .singleton]
  | .late => [.unconstrained false, .unconstrained true, .pinned false, .pinned true]
end
section
variable {C : Type u} {F : Type w}
def layerConePickerCells (kind : LayerConePickerKind) : FiniteWeightedTable (Nat × Nat × Nat) :=
  (layerConePickerRegimes kind).map (fun regime => (layerConePickerRegimeKey regime, layerIncomingRegimeSign regime))
end
section

def layerConePickerKeyAdd (first second : LayerConePickerKey) : LayerConePickerKey :=
  (first.fst + second.fst, first.snd.fst + second.snd.fst, first.snd.snd + second.snd.snd)
end
section

def layerConePickerRawConvolve (first second : FiniteWeightedTable LayerConePickerKey) :
    FiniteWeightedTable LayerConePickerKey :=
  first.flatMap (fun entry => second.map (fun other =>
    (layerConePickerKeyAdd entry.fst other.fst, entry.snd * other.snd)))
end
section

def layerConePickerConvolve (first second : FiniteWeightedTable LayerConePickerKey) :
    FiniteWeightedTable LayerConePickerKey :=
  weightedTableCompact (layerConePickerRawConvolve first second)
end
section

def layerConePickerFold : List LayerConePickerKind → FiniteWeightedTable LayerConePickerKey
  | [] => [((0, 0, 0), 1)]
  | kind :: rest => layerConePickerConvolve (layerConePickerFold rest) (layerConePickerCells kind)
end
section

def layerConePickerGroups (plain single late : Nat) : FiniteWeightedTable LayerConePickerKey :=
  layerConePickerFold (List.replicate plain .plain ++ List.replicate single .single ++ List.replicate late .late)
end
section
variable {C : Type u} {F : Type w} {V : Type q}
def layerFreshPacketPinned (counts : LayerFreshPacketCounts) : Nat :=
  counts (true, false) + counts (true, true)
end
section
variable {C : Type u} {F : Type w} {V : Type q}
def layerFreshPacketDirect (counts : LayerFreshPacketCounts) : Nat :=
  counts (false, true) + counts (true, true)
end
section
variable {C : Type u} {F : Type w} {V : Type q}
def layerFreshPacketOlder (counts : LayerFreshPacketCounts) : Nat :=
  counts (false, false) + counts (false, true) + counts (true, false) + counts (true, true)
end
section
variable {C : Type u} {F : Type w} {V : Type q}
def layerFreshPacketPrevious (counts : LayerFreshPacketCounts) : Nat :=
  counts (false, false) + counts (false, true)
end
section
variable {C : Type u} {F : Type w}
def layerPlainPacketSummary (cone : LayerConePickerKey) (fresh : LayerFreshPacketCounts)
    (previousReturn olderReturn : Bool) (returnDirect : Nat) : LayerPlainRegimeSummary where
  previousTargets := cone.fst + layerFreshPacketPrevious fresh
  olderTargets := cone.fst + cone.snd.fst + layerFreshPacketOlder fresh
  previousReturn := previousReturn
  olderReturn := olderReturn
  direct := cone.snd.snd + layerFreshPacketDirect fresh + returnDirect
  returnDirect := returnDirect
end
section
variable {C : Type u} {F : Type w}
def layerReturnPacketOlder (key : LayerConePickerKey) : Bool := decide (0 < key.fst + key.snd.fst)
end
section
variable {C : Type u} {F : Type w}
def layerReturnPacketPrevious (key : LayerConePickerKey) : Bool := decide (0 < key.fst)
end
section
variable {C : Type u} {F : Type w}
def layerReturnPickerTable (present : Bool) : FiniteWeightedTable LayerConePickerKey :=
  if present then layerConePickerCells .late else [((0, 0, 0), 1)]
end
section
variable {K : Type u} {J : Type w}
def weightedTableBind (table : FiniteWeightedTable K)
    (branch : K → FiniteWeightedTable J) : FiniteWeightedTable J :=
  table.flatMap (fun entry => weightedTableScale entry.snd (branch entry.fst))
end
section
variable {C : Type u}
def layerPlainProductionNumericPacketTable (plain single late : Nat) (returnPresent : Bool)
    (fresh : LayerFreshPacketCounts) : FiniteWeightedTable LayerPlainRegimeSummary :=
  weightedTableBind (layerConePickerGroups plain single late) (fun cone =>
    weightedTableBind (layerReturnPickerTable returnPresent) (fun ret =>
      [(layerPlainPacketSummary cone fresh (layerReturnPacketPrevious ret)
        (layerReturnPacketOlder ret) ret.snd.snd, AlternatingSign (layerFreshPacketPinned fresh))]))
end
section
variable {C : Type u}
def layerPlainProductionIncomingTable [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) : FiniteWeightedTable LayerPlainRegimeSummary :=
  let kinds := layerPlainProductionCacheConeKinds cones focus cache chosen
  weightedTableBind (layerPlainProductionFreshRowTable fresh) (fun row =>
    layerPlainProductionNumericPacketTable
      (layerConePickerKindCount .plain kinds) (layerConePickerKindCount .single kinds)
      (layerConePickerKindCount .late kinds) pickedReturn (fun code => (row.val code).val))
end
section
variable {C : Type u}
def layerPlainProductionSelectedSize (cones : FiniteListing C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) : Nat :=
  (cones.elements.filter chosen).length + fresh + (if pickedReturn then 1 else 0)
end
section
variable {C : Type u}
def layerPlainProductionInitialTransition (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) :
    LayerPlainProductionCacheData C × (Nat × Nat × Bool) :=
  (layerPlainProductionCacheNext cache chosen fresh (fun _ => 0) pickedReturn,
    (layerPlainProductionSelectedSize cones chosen fresh pickedReturn, 0, pickedReturn))
end
section
variable {C : Type u}
theorem layer_plain_cache_next_valid (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) (chosen : C → Bool)
    (fresh : Nat) (merged : Bool → Nat) (pickedReturn : Bool) (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn) : LayerPlainProductionCacheValid
    focus (layerPlainProductionCacheNext cache chosen fresh merged pickedReturn) := by sorry
end
section
variable {C : Type u}
def layerPlainProductionInitialChild (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn) :
    LayerPlainProductionDescendingChild cones focus cache :=
  ⟨layerPlainProductionInitialTransition cones cache chosen fresh pickedReturn,
    layer_plain_cache_next_valid focus cache valid chosen fresh (fun _ => 0) pickedReturn legal,
    layer_plain_cache_next_decreases cones focus cache chosen fresh (fun _ => 0) pickedReturn legal⟩
end
section
variable {C : Type u}
theorem layer_plain_cache_record_legal [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (record :
    LayerPlainProductionRecord cones focus cache) : LayerPlainProductionSelectionSpec focus cache record.val.fst.fst record.val.snd.val record.val.fst.snd := by sorry
end
section
variable {C : Type u}
def layerPlainProductionRecordChildTable [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (record : LayerPlainProductionRecord cones focus cache) :
    FiniteWeightedTable (LayerPlainProductionDescendingChild cones focus cache) :=
  let chosen := record.val.fst.fst
  let fresh := record.val.snd.val
  let pickedReturn := record.val.fst.snd
  let legal := layer_plain_cache_record_legal cones focus cache record
  if layerPlainProductionCacheFirstCheck cones cache = true then
    [(layerPlainProductionInitialChild cones focus cache valid chosen fresh pickedReturn legal, 1)]
  else weightedTableBind
    (layerPlainProductionIncomingTable cones focus cache chosen fresh pickedReturn)
    (layerPlainProductionClassChildTable cones focus cache valid chosen fresh pickedReturn legal)
end
section
variable {C : Type u} {F : Type}
def layerPlainProductionRawRecordListing [DecidableEq C] (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : FiniteListing (LayerPlainProductionRawRecord cache) :=
  productListing
    (productListing (computablePiListing cones (fun _ => boolListing) (fun _ => false)) boolListing)
    (finListing (cache.unplacedPhysical + 1))
end
section
variable {C : Type u} {F : Type}
def layerPlainProductionRecordListing [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) :
    FiniteListing (LayerPlainProductionRecord cones focus cache) where
  elements := ((layerPlainProductionRawRecordListing cones cache).elements.filter
    (layerPlainProductionRecordCheck cones focus cache)).attach.map
      (fun record => ⟨record.val, (List.mem_filter.mp record.property).2⟩)
  nodup := by
    let filtered := (layerPlainProductionRawRecordListing cones cache).elements.filter
      (layerPlainProductionRecordCheck cones focus cache)
    have clean : filtered.Nodup := (layerPlainProductionRawRecordListing cones cache).nodup.filter _
    have attached : filtered.attach.Nodup := by
      have mapped : (filtered.attach.map Subtype.val).Nodup := by
        rw [List.attach_map_subtype_val]
        exact clean
      exact List.Pairwise.of_map Subtype.val
        (fun first second different same => different (congrArg Subtype.val same)) mapped
    apply List.Pairwise.map _ _ attached
    intro first second different same
    apply different
    exact Subtype.ext (congrArg (fun record : LayerPlainProductionRecord cones focus cache => record.val) same)
  complete record := by
    have member := List.mem_filter.mpr
      ⟨(layerPlainProductionRawRecordListing cones cache).complete record.val, record.property⟩
    exact List.mem_map.mpr ⟨⟨record.val, member⟩, List.mem_attach _ _, Subtype.ext rfl⟩
end
section
variable {C : Type u}
def layerPlainProductionWeightedRecordTable [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) :
    FiniteWeightedTable (LayerPlainProductionRecord cones focus cache) :=
  (layerPlainProductionRecordListing cones focus cache).elements.map (fun record =>
    (record, (Binomial cache.unplacedPhysical record.val.snd.val : Int)))
end
section
variable {C : Type u}
def layerPlainProductionRawChildTable [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) :
    FiniteWeightedTable (LayerPlainProductionDescendingChild cones focus cache) :=
  weightedTableBind (layerPlainProductionWeightedRecordTable cones focus cache) (fun record =>
    if layerPlainProductionFedRecordCheck cones focus cache record.val = true then
      layerPlainProductionRecordChildTable cones focus cache valid record
    else [])
end
section
variable {C : Type u}
def layerPlainProductionCompactChildTable [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) :
    FiniteWeightedTable (LayerPlainProductionDescendingChild cones focus cache) :=
  letI := layerPlainProductionDescendingChildDecidableEq cones focus cache
  weightedTableCompact (layerPlainProductionRawChildTable cones focus cache valid)
end
section
variable {C : Type u}
def layerPlainProductionMemoFind (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) :
    LayerPlainProductionMemo focus → Option (FiniteWeightedTable (Nat × Nat × Bool))
  | [] => none
  | entry :: rest =>
      if layerPlainProductionEncodeCache cones entry.cache = layerPlainProductionEncodeCache cones cache then
        some entry.table
      else layerPlainProductionMemoFind cones focus cache rest
end
section
variable {C : Type u}
def layerPlainProductionCacheTerminalCheck (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Bool :=
  cones.elements.all (fun c => cache.previousCones c || cache.olderCones c) &&
    decide (cache.unplacedPhysical = 0 ∧ cache.returnStatus ≠ 1)
end
section
variable {C : Type u}
def layerPlainProductionCacheTerminalWeight (cache : LayerPlainProductionCacheData C) : Nat :=
  2 ^ cache.olderPhysical true
end
section
variable {C : Type u}
def layerPlainProductionCacheTerminalTable (cache : LayerPlainProductionCacheData C) :
    FiniteWeightedTable (Nat × Nat × Bool) :=
  [((0, 0, false), (layerPlainProductionCacheTerminalWeight cache : Int))]
end
section
variable {C : Type u} {K : Type w} {F : Type}
def layerPlainProductionZeroTable (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : FiniteWeightedTable (Nat × Nat × Bool) :=
  if layerPlainProductionCacheTerminalCheck cones cache = true then layerPlainProductionCacheTerminalTable cache
  else []
end
section
variable {C : Type u}
def layerPlainProductionMemoEvaluate [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (memo : LayerPlainProductionMemo focus) :
    FiniteWeightedTable (Nat × Nat × Bool) × LayerPlainProductionMemo focus :=
  match layerPlainProductionMemoFind cones focus cache memo with
  | some table => (table, memo)
  | none =>
      let queried := layerPlainProductionChildRequests cones focus cache
        (fun child nextMemo => layerPlainProductionMemoEvaluate cones focus child.val.fst child.property.1 nextMemo)
        (layerPlainProductionCompactChildTable cones focus cache valid) memo
      let table := weightedTableCompact (layerPlainProductionZeroTable cones cache ++ queried.fst)
      (table, ⟨cache, valid, table⟩ :: queried.snd)
termination_by layerPlainProductionCacheRemaining cones cache
decreasing_by exact child.property.2
end
section
variable {C : Type u} {F : Type}
def layerPlainProductionRootCache (C : Type u) (physical : Nat) (returnPresent : Bool) :
    LayerPlainProductionCacheData C where
  previousCones := fun _ => false
  olderCones := fun _ => false
  previousPhysical := 0
  olderPhysical := fun _ => 0
  unplacedPhysical := physical
  returnStatus := if returnPresent then 1 else 0
end
section
variable {C : Type u} {F : Type}
theorem layer_plain_raw_root_cache_valid (focus : C → Option C) (physical : Nat) (returnPresent : Bool) : LayerPlainProductionCacheValid focus (layerPlainProductionRootCache C
    physical returnPresent) := by sorry
end
section
variable {C : Type u}
def layerPlainProductionMemoRootTable [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (physical : Nat) (returnPresent : Bool) : FiniteWeightedTable (Nat × Nat × Bool) :=
  (layerPlainProductionMemoEvaluate cones focus (layerPlainProductionRootCache C physical returnPresent)
    (layer_plain_raw_root_cache_valid focus physical returnPresent) []).fst
end
section
variable {C : Type u} {F : Type}
def layerRefinedProductionExitCheck [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (up : C → Bool) : Bool :=
  cones.elements.all (fun c => decide (focus c = none ↔ up c = true))
end
section
variable {C : Type u} {F : Type}
def layerRefinedProductionPortalCheck [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (allowed : C → Bool) : Bool :=
  cones.elements.all (fun c => allowed c ||
    cones.elements.any (fun a => decide (focus a = some c)))
end
section
variable {K : Type u} {J : Type w}
def weightedTableLookup [DecidableEq K] (table : FiniteWeightedTable K) (key : K) : Int :=
  weightedTableObservation table (fun candidate => if candidate = key then 1 else 0)
end
section
variable {C : Type u} {F : Type}
def layerPlainProductionMaskedRootQuery [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (allowed up : C → Bool) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) : Int :=
  if layerRefinedProductionPortalCheck cones focus allowed = true then
    if layerRefinedProductionExitCheck cones focus up = true then
      weightedTableLookup (layerPlainProductionMemoRootTable cones focus physical returnPresent) key
    else 0
  else 0
end
section

theorem layer_focus_shape_nonroot_parent (code : LayerFocusShapeCode) (vertex : LayerFocusShapeVertex code) (nonempty : vertex.val.dropLast ≠ []) : vertex.val.dropLast ∈
    layerFocusShapeNonrootAddresses code := by sorry
end
section

def layerFocusShapeFocusValue (code : LayerFocusShapeCode) (vertex : LayerFocusShapeVertex code) :
    Option (LayerFocusShapeVertex code) :=
  if empty : vertex.val.dropLast = [] then none
  else some ⟨vertex.val.dropLast, layer_focus_shape_nonroot_parent code vertex empty⟩
end
section

theorem layer_focus_shape_focus_acyclic (code : LayerFocusShapeCode) : Acyclic (fun a b => layerFocusShapeFocusValue code a = some b) := by sorry
end
section

def layerFocusShapeForest (code : LayerFocusShapeCode) : RootedFocusForest (LayerFocusShapeVertex code) :=
  ⟨layerFocusShapeFocusValue code, layer_focus_shape_focus_acyclic code⟩
end
section
variable {V : Type u} {W : Type w} {I : Type z}
abbrev ColoredLabelIso (sourceTag : V → I) (targetTag : W → I) :=
  {labels : LabelIso V W // ∀ v, targetTag (labels.forward v) = sourceTag v}
end
section
variable {I : Type u} {C : Type w}
def fiberwiseLabelIso {A : C → Type u} {B : C → Type z}
    (labels : ∀ c, LabelIso (A c) (B c)) : LabelIso (Sigma A) (Sigma B) where
  forward := fun i => ⟨i.fst, (labels i.fst).forward i.snd⟩
  backward := fun i => ⟨i.fst, (labels i.fst).backward i.snd⟩
  left_inverse := fun ⟨c, i⟩ => congrArg (Sigma.mk c) ((labels c).left_inverse i)
  right_inverse := fun ⟨c, i⟩ => congrArg (Sigma.mk c) ((labels c).right_inverse i)
end
section
variable {V : Type u} {W : Type v} {I : Type w}
def nativeListingLabels [DecidableEq V] (vertices : FiniteListing V) :
    LabelIso V (Fin vertices.elements.length) where
  forward vertex := ⟨vertices.elements.idxOf vertex, List.idxOf_lt_length_of_mem (vertices.complete vertex)⟩
  backward index := vertices.elements[index.val]
  left_inverse vertex := List.getElem_idxOf (List.idxOf_lt_length_of_mem (vertices.complete vertex))
  right_inverse index := Fin.ext (vertices.nodup.idxOf_getElem index.val index.isLt)
end
section
variable {V : Type u} {W : Type v} {I : Type w}
def nativeEqualSizeLabels [DecidableEq V] [DecidableEq W]
    (source : FiniteListing V) (target : FiniteListing W)
    (same : source.elements.length = target.elements.length) : LabelIso V W :=
  (nativeListingLabels source).trans ((finLabelIso same).trans (nativeListingLabels target).symm)
end
section
variable {V : Type u} {W : Type v} {I : Type w}
def nativeTagFiberListing [DecidableEq I] (vertices : FiniteListing V) (tag : V → I) (color : I) :
    FiniteListing (TagFiber tag color) where
  elements := (vertices.elements.filter (fun vertex => decide (tag vertex = color))).attach.map
    (fun vertex => ⟨vertex.val, of_decide_eq_true
      (show decide (tag vertex.val = color) = true from
        (List.mem_filter (p := fun v : V => decide (tag v = color))).mp vertex.property |>.2)⟩)
  nodup := by
    have mapped : (((vertices.elements.filter (fun vertex => decide (tag vertex = color))).attach.map
        (fun vertex => (⟨vertex.val, of_decide_eq_true
          (show decide (tag vertex.val = color) = true from
            (List.mem_filter (p := fun v : V => decide (tag v = color))).mp vertex.property |>.2)⟩ :
          TagFiber tag color))).map Subtype.val).Nodup := by
      simp only [List.map_map, Function.comp_def]
      change ((vertices.elements.filter (fun vertex => decide (tag vertex = color))).attach.map Subtype.val).Nodup
      rw [List.attach_map_subtype_val]
      exact vertices.nodup.filter _
    exact List.Pairwise.of_map Subtype.val
      (fun a b different same => different (congrArg Subtype.val same)) mapped
  complete vertex := List.mem_map.mpr
    ⟨⟨vertex.val, List.mem_filter.mpr ⟨vertices.complete vertex.val, by simp only [vertex.property, decide_true]⟩⟩,
      List.mem_attach _ _, rfl⟩
end
section
variable {V : Type u} {W : Type v} {I : Type w}
theorem native_tag_fiber_listing_length [DecidableEq I] (vertices : FiniteListing V) (tag : V → I) (color : I) : (nativeTagFiberListing vertices tag color).elements.length =
    (vertices.elements.filter (fun vertex => decide (tag vertex = color))).length := by sorry
end
section
variable {I : Type u} {C : Type w}
def tagFiberCoordinates (tag : I → C) : LabelIso I (Sigma (TagFiber tag)) where
  forward := fun i => ⟨tag i, ⟨i, rfl⟩⟩
  backward := fun i => i.snd.val
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨c, i, same⟩
    cases same
    rfl
end
end PublicationFinalTowers
end PublicationInitialUniverses
section PublicationTagUniverses
universe u v w
variable {V : Type u} {W : Type v} {I : Type w}
def nativeEqualTagLabels [DecidableEq V] [DecidableEq W] [DecidableEq I]
    (source : FiniteListing V) (target : FiniteListing W) (sourceTag : V → I) (targetTag : W → I)
    (same : ∀ color, (source.elements.filter (fun vertex => decide (sourceTag vertex = color))).length =
      (target.elements.filter (fun vertex => decide (targetTag vertex = color))).length) :
    ColoredLabelIso sourceTag targetTag :=
  ⟨(tagFiberCoordinates sourceTag).trans
    ((fiberwiseLabelIso (fun color => nativeEqualSizeLabels
      (V := {vertex : V // sourceTag vertex = color}) (W := {vertex : W // targetTag vertex = color})
      (nativeTagFiberListing source sourceTag color) (nativeTagFiberListing target targetTag color)
      ((native_tag_fiber_listing_length source sourceTag color).trans
        ((same color).trans (native_tag_fiber_listing_length target targetTag color).symm)))).trans
      (tagFiberCoordinates targetTag).symm),
    fun vertex => ((nativeEqualSizeLabels
      (V := {v : V // sourceTag v = sourceTag vertex}) (W := {v : W // targetTag v = sourceTag vertex})
      (nativeTagFiberListing source sourceTag (sourceTag vertex))
      (nativeTagFiberListing target targetTag (sourceTag vertex))
      ((native_tag_fiber_listing_length source sourceTag (sourceTag vertex)).trans
        ((same (sourceTag vertex)).trans
          (native_tag_fiber_listing_length target targetTag (sourceTag vertex)).symm))).forward ⟨vertex, rfl⟩).property⟩
end PublicationTagUniverses
section PublicationInitialUniverses
universe u w v
variable {V : Type u} {Q : Type v} {W : Type w}
open Classical
section PublicationFinalTowers
set_option autoImplicit false
universe p z q c d e f r s t
open Classical
section
variable {C : Type u}
def layerFocusShapeLabelAllocation [DecidableEq C] (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (targetTag : C → Bool × Bool)
    (same : ∀ color, layerFocusShapeClassPopulation code color =
      (cones.elements.filter (fun vertex => decide (targetTag vertex = color))).length) :
    ColoredLabelIso (layerFocusShapeClassTag code) targetTag :=
  nativeEqualTagLabels (layerFocusShapeVertexListing code) cones (layerFocusShapeClassTag code) targetTag same
end
section
variable {C : Type u}
def layerFocusShapeAllocatedForest [DecidableEq C] (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (targetTag : C → Bool × Bool)
    (same : ∀ color, layerFocusShapeClassPopulation code color =
      (cones.elements.filter (fun vertex => decide (targetTag vertex = color))).length) : RootedFocusForest C :=
  transportForest (layerFocusShapeLabelAllocation code cones targetTag same).val (layerFocusShapeForest code)
end
section
variable {C : Type u}
theorem layer_focus_shape_allocated_forest_chart [DecidableEq C] (code : LayerFocusShapeCode) (cones : FiniteListing C) (targetTag : C → Bool × Bool) (same : ∀ color,
    layerFocusShapeClassPopulation code color = (cones.elements.filter (fun vertex => decide (targetTag vertex = color))).length) (vertex : C) : focusChartTag
    (layerFocusShapeAllocatedForest code cones targetTag same) vertex = targetTag vertex := by sorry
end
section
variable {C : Type u}
def layerFocusShapeAllocatedMarkedShape [DecidableEq C] (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (targetTag : C → Bool × Bool)
    (same : ∀ color, layerFocusShapeClassPopulation code color =
      (cones.elements.filter (fun vertex => decide (targetTag vertex = color))).length) :
    FocusMarkedShapeFamily (layerFocusShapeForest code) targetTag :=
  ⟨layerFocusShapeAllocatedForest code cones targetTag same,
    ⟨(layerFocusShapeLabelAllocation code cones targetTag same).val, rfl⟩,
    layer_focus_shape_allocated_forest_chart code cones targetTag same⟩
end
section
variable {C : Type u}
def layerFocusShapeAllocationCheck (code : LayerFocusShapeCode) (cones : FiniteListing C)
    (targetTag : C → Bool × Bool) : Bool :=
  focusChartClassListing.elements.all (fun color => decide (layerFocusShapeClassPopulation code color =
    (cones.elements.filter (fun vertex => decide (targetTag vertex = color))).length))
end
section
variable {C : Type u}
theorem layer_focus_shape_allocation_check_iff (code : LayerFocusShapeCode) (cones : FiniteListing C) (targetTag : C → Bool × Bool) : layerFocusShapeAllocationCheck code cones
    targetTag = true ↔ ∀ color, layerFocusShapeClassPopulation code color = (cones.elements.filter (fun vertex => decide (targetTag vertex = color))).length := by sorry
end
section
variable {C : Type u}
def layerFocusShapeCheckedRepresentative [DecidableEq C] (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (targetTag : C → Bool × Bool) :
    Option (FocusMarkedShapeFamily (layerFocusShapeForest code) targetTag) :=
  if checked : layerFocusShapeAllocationCheck code cones targetTag = true then
    some (layerFocusShapeAllocatedMarkedShape code cones targetTag
      ((layer_focus_shape_allocation_check_iff code cones targetTag).mp checked))
  else none
end
section

def layerFocusShapeDistinctChildren : List LayerFocusShapeCode → List LayerFocusShapeCode
  | [] => []
  | child :: children =>
    let rest := layerFocusShapeDistinctChildren children
    if child ∈ rest then rest else child :: rest
end
section

def layerFocusShapeChildPermutationWeight (children : List LayerFocusShapeCode) : Nat :=
  ((layerFocusShapeDistinctChildren children).map (fun code =>
    Factorial (children.countP (fun child => decide (child = code))))).prod
end
section

mutual
def layerFocusShapeAutomorphismWeight : LayerFocusShapeCode → Nat
  | .node children => layerFocusShapeChildPermutationWeight children * layerFocusShapeChildAutomorphismProduct children
def layerFocusShapeChildAutomorphismProduct : List LayerFocusShapeCode → Nat
  | [] => 1
  | child :: children => layerFocusShapeAutomorphismWeight child * layerFocusShapeChildAutomorphismProduct children
end
end
section

def layerFocusShapeFactorialNumerator (code : LayerFocusShapeCode) : Nat :=
  (focusChartClassListing.elements.map (fun tag => Factorial (layerFocusShapeClassPopulation code tag))).prod
end
section

def layerFocusShapeNativeLabelMultiplicity (code : LayerFocusShapeCode) : Nat :=
  layerFocusShapeFactorialNumerator code / layerFocusShapeAutomorphismWeight code
end
section
variable {C : Type u} {F : Type}
def layerRefinedProductionPortalMultiplicity (cones : FiniteListing C)
    (allowed up : C → Bool) (inside outside : Nat) : Nat :=
  let upSize := (cones.elements.filter up).length
  let pX := (cones.elements.filter (fun c => up c && !allowed c)).length
  let pOther := (cones.elements.filter (fun c => !up c && !allowed c)).length
  (if pX ≤ inside then Binomial (upSize - pX) (inside - pX) else 0) *
    (if pOther ≤ outside then Binomial (cones.elements.length - upSize - pOther) (outside - pOther) else 0)
end
section
variable {V : Type u}
def nativeForcedPopulation (vertices : FiniteListing V) (allowed : V → Bool) : Nat :=
  (vertices.elements.filter (fun vertex => !allowed vertex)).length
end
section
variable {C : Type u}
def nativePortalAllocationCheck (cones : FiniteListing C) (allowed up : C → Bool)
    (inside outside : Nat) : Bool :=
  decide (nativeForcedPopulation (nativeTagFiberListing cones up true) (fun vertex => allowed vertex.val) ≤ inside ∧
    inside ≤ (nativeTagFiberListing cones up true).elements.length ∧
    nativeForcedPopulation (nativeTagFiberListing cones up false) (fun vertex => allowed vertex.val) ≤ outside ∧
    outside ≤ (nativeTagFiberListing cones up false).elements.length)
end
section
variable {V : Type u}
def nativeCoverMask [DecidableEq V] (vertices : FiniteListing V) (allowed : V → Bool)
    (count : Nat) (vertex : V) : Bool :=
  if optional : allowed vertex = true then
    decide (((nativeListingLabels (V := {v : V // allowed v = true})
      (nativeTagFiberListing vertices allowed true)).forward ⟨vertex, optional⟩).val <
        count - nativeForcedPopulation vertices allowed)
  else true
end
section
variable {C : Type u}
def nativePortalTargetMask [DecidableEq C] (cones : FiniteListing C) (allowed up : C → Bool)
    (inside outside : Nat) (vertex : C) : Bool :=
  if first : up vertex = true then
    nativeCoverMask (V := {v : C // up v = true}) (nativeTagFiberListing cones up true)
      (fun vertex => allowed vertex.val) inside ⟨vertex, first⟩
  else nativeCoverMask (V := {v : C // up v = false}) (nativeTagFiberListing cones up false)
    (fun vertex => allowed vertex.val) outside ⟨vertex, Bool.eq_false_iff.mpr first⟩
end
section
variable {C : Type u}
def nativePortalTargetTag [DecidableEq C] (cones : FiniteListing C) (allowed up : C → Bool)
    (inside outside : Nat) (vertex : C) : Bool × Bool :=
  (up vertex, nativePortalTargetMask cones allowed up inside outside vertex)
end
section
variable {C : Type u}
def layerProductionAllocatedPortalValue [DecidableEq C] (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (allowed up : C → Bool) (inside outside : Nat)
    (value : RootedFocusForest C → Int) : Int :=
  if nativePortalAllocationCheck cones allowed up inside outside = true then
    match layerFocusShapeCheckedRepresentative code cones (nativePortalTargetTag cones allowed up inside outside) with
    | none => 0
    | some representative => (layerRefinedProductionPortalMultiplicity cones allowed up inside outside : Int) *
        ((layerFocusShapeNativeLabelMultiplicity code : Int) * value representative.val)
  else 0
end
section
variable {C : Type u} {F : Type}
def layerPlainProductionGeneratedOrbitQuery [DecidableEq C] (cones : FiniteListing C)
    (allowed up : C → Bool) (physical : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool) : Int :=
  ((layerFocusShapeCodes (cones.elements.length + 1)).map (fun code =>
    layerProductionAllocatedPortalValue code cones allowed up
      (layerFocusShapeInsideTargetCount code) (layerFocusShapeOutsideTargetCount code)
      (fun forest => layerPlainProductionMaskedRootQuery cones forest.val allowed up physical returnPresent key))).sum
end
section
variable {C : Type u} {F : Type w}
def levelForcedExitMaskCheck (cones : FiniteListing C) (forced up : C → Bool) : Bool :=
  cones.elements.all (fun c => decide (forced c = true → up c = true))
end
section
variable {C : Type u} {F : Type}
def levelForcedExitAssemblyPlainOrbitQuery [DecidableEq C] (cones : FiniteListing C)
    (allowed forced : C → Bool) (physical : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool) : Int :=
  ((computablePiListing cones (fun _ => boolListing) (fun _ => false)).elements.map (fun up =>
    if levelForcedExitMaskCheck cones forced up = true then
      layerPlainProductionGeneratedOrbitQuery cones allowed up physical returnPresent key else 0)).sum
end
section
variable {C : Type u} {F : Type}
def levelForcedExitAssemblyPlainOrbitCount [DecidableEq C] (cones : FiniteListing C)
    (allowed forced : C → Bool) (physical : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool) : Nat :=
  (levelForcedExitAssemblyPlainOrbitQuery cones allowed forced physical returnPresent key).toNat
end
section

def levelSlotRootMarkFlag : LevelSlotRootColor → Bool
  | .mark => true
  | .child => false
  | .filler => false
end
section
variable {C : Type u} {F : Type}
def levelSlotRecursiveAssemblyCoefficient {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (freeCount : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool) : Nat :=
  levelForcedExitAssemblyPlainOrbitCount (finListing c)
    (fun i => levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)
    (fun i => (signatures i).absorbed) (freeCount - bitValue returnPresent) returnPresent key
end
section
variable {c : Nat}
def levelSlotRecursiveCoefficientProduct (signatures : Fin c → LevelSlotSignature)
    (coefficients : ∀ i, LevelSlotRecursiveKey (signatures i) → Nat)
    (word : ∀ i, LevelSlotRecursiveKey (signatures i)) : Nat :=
  ((finListing c).elements.map (fun i => coefficients i (word i))).prod
end
section

def levelFiniteRefinedKeyZero (k childBudget : Nat) : LevelFiniteRefinedKey k childBudget :=
  ((⟨0, Nat.zero_lt_succ k⟩, false), (fun _ => ⟨0, Nat.zero_lt_succ childBudget⟩, ⟨0, Nat.zero_lt_succ k⟩))
end
section
variable {R : Type u}
def levelFiniteRefinedKeyExecutableWordListing [DecidableEq R] (roots : FiniteListing R) (dimensions childBudgets : R → Nat) :
    FiniteListing (∀ root, LevelFiniteRefinedKey (dimensions root) (childBudgets root)) :=
  computablePiListing roots (fun root => levelFiniteRefinedKeyExecutableListing (dimensions root) (childBudgets root))
    (fun root => levelFiniteRefinedKeyZero (dimensions root) (childBudgets root))
end
section

def levelSlotRecursiveKeyWordListing {c : Nat} (signatures : Fin c → LevelSlotSignature) :
    FiniteListing (∀ i, LevelSlotRecursiveKey (signatures i)) :=
  levelFiniteRefinedKeyExecutableWordListing (finListing c) (fun i => (signatures i).size - 1)
    (fun i => levelSlotRecursiveChildBudget (signatures i))
end
section
variable {R : Type u}
def levelRecursiveFiniteOwnRuleCheck (roots : List R) (contentKey : R → Nat × Bool) (ownEscape : R → Bool) : Bool :=
  roots.all (fun root => decide ((contentKey root).1 - bitValue (contentKey root).2 = 0 → ownEscape root = true))
end
section
variable {R : Type u}
def levelRecursiveArithmeticRootKey (contentKey : Nat × Bool) (ownEscape : Bool) : Nat × Bool :=
  (contentKey.1 - bitValue contentKey.2 + bitValue ownEscape, contentKey.2)
end
section
variable {R : Type u}
def levelRecursiveArithmeticChildren (roots : List R) (isChild : R → Bool)
    (contentKey : R → Nat × Bool) (interior : R → (Nat × Bool) → Nat)
    (ownEscape : R → Bool) (tag : Nat × Bool) : Nat :=
  (roots.map (fun root => interior root tag + bitValue (decide
    (isChild root = true ∧ levelRecursiveArithmeticRootKey (contentKey root) (ownEscape root) = tag)))).sum
end
section
variable {R : Type u}
def levelRecursiveArithmeticEntry (assemblyKey : Nat × Nat × Bool) : Nat × Bool :=
  (assemblyKey.1, assemblyKey.2.2)
end
section
variable {R : Type u}
def levelRecursiveArithmeticReturn (roots : List R) (assemblyKey : Nat × Nat × Bool) (contentReturn : R → Nat) : Nat :=
  bitValue assemblyKey.2.2 + (roots.map contentReturn).sum + assemblyKey.2.1
end
section
variable {R : Type u}
def levelRecursiveFiniteSelectionCheck (roots : List R) (assemblyKey : Nat × Nat × Bool) (isChild : R → Bool)
    (dimensions childBudgets : R → Nat) (word : ∀ root, LevelFiniteRefinedKey (dimensions root) (childBudgets root))
    (ownEscape : R → Bool) {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget) : Bool :=
  decide (levelRecursiveArithmeticEntry assemblyKey = levelFiniteRefinedEntry target) &&
    (levelBoundedDegreeShotListing bound).elements.all (fun tag => decide
      (levelRecursiveArithmeticChildren roots isChild (fun root => levelFiniteRefinedEntry (word root))
        (fun root => levelFiniteRefinedHistogram (word root)) ownEscape (tag.1.val, tag.2) =
          levelFiniteRefinedHistogram target (tag.1.val, tag.2))) &&
    decide (levelRecursiveArithmeticReturn roots assemblyKey (fun root => levelFiniteRefinedReturn (word root)) = levelFiniteRefinedReturn target)
end
section
variable {R : Type u}
def levelRecursiveFiniteOwnCheck (roots : List R) (assemblyKey : Nat × Nat × Bool) (isChild : R → Bool)
    (dimensions childBudgets : R → Nat) (word : ∀ root, LevelFiniteRefinedKey (dimensions root) (childBudgets root))
    (ownEscape : R → Bool) {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget) : Bool :=
  levelRecursiveFiniteOwnRuleCheck roots (fun root => levelFiniteRefinedEntry (word root)) ownEscape &&
    levelRecursiveFiniteSelectionCheck roots assemblyKey isChild dimensions childBudgets word ownEscape target
end
section
variable {R : Type u}
def levelRecursiveFiniteOwnCount [DecidableEq R] (roots : FiniteListing R) (assemblyKey : Nat × Nat × Bool) (isChild : R → Bool)
    (dimensions childBudgets : R → Nat) (word : ∀ root, LevelFiniteRefinedKey (dimensions root) (childBudgets root))
    {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget) : Nat :=
  ((computablePiListing roots (fun _ => boolListing) (fun _ => false)).elements.filter
    (fun ownEscape => levelRecursiveFiniteOwnCheck roots.elements assemblyKey isChild dimensions childBudgets word ownEscape target)).length
end
section
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
def levelSlotRecursiveOwnCount (signatures : Fin c → LevelSlotSignature) (assemblyKey : Nat × Nat × Bool)
    (word : ∀ i, LevelSlotRecursiveKey (signatures i)) {bound childBudget : Nat}
    (target : LevelFiniteRefinedKey bound childBudget) : Nat :=
  levelRecursiveFiniteOwnCount (finListing c) assemblyKey (fun i => levelSlotRootChildFlag (signatures i).rootColor)
    (fun i => (signatures i).size - 1) (fun i => levelSlotRecursiveChildBudget (signatures i)) word target
end
section
variable {c : Nat}
def levelSlotRecursiveCoefficientConvolution (signatures : Fin c → LevelSlotSignature)
    (freeCount : Nat) (returnPresent : Bool) {bound childBudget : Nat}
    (target : LevelFiniteRefinedKey bound childBudget)
    (coefficients : ∀ i, LevelSlotRecursiveKey (signatures i) → Nat) : Nat :=
  ((levelAssemblyFinitePlainKeyListing c freeCount).elements.map (fun key =>
    levelSlotRecursiveAssemblyCoefficient signatures freeCount returnPresent (levelAssemblyFinitePlainKeyValue key) *
    ((levelSlotRecursiveKeyWordListing signatures).elements.map (fun word =>
      levelSlotRecursiveCoefficientProduct signatures coefficients word *
        levelSlotRecursiveOwnCount signatures (levelAssemblyFinitePlainKeyValue key) word target)).sum)).sum
end
section
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
def levelSlotRecursiveFreeCount (parentSize : Nat) (signatures : Fin c → LevelSlotSignature) : Nat :=
  parentSize - ((finListing c).elements.map (fun i => (signatures i).size - 1)).sum - c
end
section
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
def levelSlotRecursiveAbsorbedCount (signatures : Fin c → LevelSlotSignature) : Nat :=
  ((finListing c).elements.map (fun i => bitValue (signatures i).absorbed)).sum
end
section
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
def levelSlotRecursiveResidualReturn (parentReturn : Bool) (signatures : Fin c → LevelSlotSignature) : Bool :=
  decide (bitValue parentReturn - levelSlotRecursiveAbsorbedCount signatures = 1)
end
section
variable {A : Type u}
def computableSubtypeListing (source : FiniteListing A) (allowed : A → Prop)
    [DecidablePred allowed] : FiniteListing {a : A // allowed a} where
  elements := (source.elements.filter (fun a => decide (allowed a))).attach.map (fun a =>
    (⟨a.val, by
      have hit : decide (allowed a.val) = true := (List.mem_filter.mp a.property).2
      exact of_decide_eq_true hit⟩ : {a : A // allowed a}))
  nodup := by
    have filtered := source.nodup.filter (fun a => decide (allowed a))
    have attached : (source.elements.filter (fun a => decide (allowed a))).attach.Nodup := by
      have mapped : ((source.elements.filter (fun a => decide (allowed a))).attach.map Subtype.val).Nodup := by
        rw [List.attach_map_subtype_val]
        exact filtered
      exact List.Pairwise.of_map Subtype.val (fun first second different same =>
        different (congrArg Subtype.val same)) mapped
    apply List.Pairwise.map _ _ attached
    intro first second different same
    apply different
    exact Subtype.ext (congrArg (fun a : {a : A // allowed a} => a.val) same)
  complete a := by
    have member : a.val ∈ source.elements.filter (fun a => decide (allowed a)) :=
      List.mem_filter.mpr ⟨source.complete a.val, decide_eq_true a.property⟩
    exact List.mem_map.mpr ⟨⟨a.val, member⟩, List.mem_attach _ _, Subtype.ext rfl⟩
end
section

abbrev LevelBoundedSlotSignatureCoordinates (k : Nat) :=
  Fin (k + 1) × (Fin (k + 1) × (Fin (k + 1) × (Bool × LevelSlotRootColor)))
end
section
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
theorem level_slot_signature_ext {first second : LevelSlotSignature} (size : first.size = second.size) (marked : first.markCount = second.markCount) (child : first.childCount =
    second.childCount) (absorbed : first.absorbed = second.absorbed) (color : first.rootColor = second.rootColor) : first = second := by sorry
end
section

def levelBoundedSlotSignatureCoordinatesLabels (k : Nat) :
    LabelIso (LevelBoundedSlotSignatureCoordinates k) (LevelBoundedSlotSignature k) where
  forward := fun cell => ⟨⟨cell.1.val, cell.2.1.val, cell.2.2.1.val, cell.2.2.2.1, cell.2.2.2.2⟩,
    (by change cell.1.val ≤ k; have bound := cell.1.isLt; omega),
    (by change cell.2.1.val ≤ k; have bound := cell.2.1.isLt; omega),
    (by change cell.2.2.1.val ≤ k; have bound := cell.2.2.1.isLt; omega)⟩
  backward := fun signature =>
    (⟨signature.val.size, Nat.lt_succ_of_le signature.property.1⟩,
      ⟨signature.val.markCount, Nat.lt_succ_of_le signature.property.2.1⟩,
      ⟨signature.val.childCount, Nat.lt_succ_of_le signature.property.2.2⟩,
      signature.val.absorbed, signature.val.rootColor)
  left_inverse := fun _ => rfl
  right_inverse := fun _ => Subtype.ext (level_slot_signature_ext rfl rfl rfl rfl rfl)
end
section

def levelSlotRootColorListing : FiniteListing LevelSlotRootColor where
  elements := [.mark, .child, .filler]
  nodup := by simp
  complete := by intro color; cases color <;> simp
end
section

def levelBoundedSlotSignatureCoordinatesListing (k : Nat) : FiniteListing (LevelBoundedSlotSignatureCoordinates k) :=
  productListing (finListing (k + 1)) (productListing (finListing (k + 1))
    (productListing (finListing (k + 1)) (productListing boolListing levelSlotRootColorListing)))
end
section

def levelBoundedSlotSignatureExecutableListing (k : Nat) : FiniteListing (LevelBoundedSlotSignature k) := by
  let coordinates := levelBoundedSlotSignatureCoordinatesListing k
  let labels := levelBoundedSlotSignatureCoordinatesLabels k
  refine ⟨coordinates.elements.map labels.forward, ?_, ?_⟩
  · apply nodup_map_on coordinates.nodup
    intro first second _ _ same
    have original := congrArg labels.backward same
    simpa only [labels.left_inverse] using original
  · intro signature
    exact List.mem_map.mpr ⟨labels.backward signature, coordinates.complete _, labels.right_inverse signature⟩
end
section

def levelBoundedSlotSignatureZero (k : Nat) : LevelBoundedSlotSignature k :=
  ⟨⟨0, 0, 0, false, .mark⟩, Nat.zero_le k, Nat.zero_le k, Nat.zero_le k⟩
end
section

def levelSlotSignatureWordExecutableListing (k c : Nat) : FiniteListing (LevelSlotSignatureWord k c) :=
  computableSubtypeListing
    (computablePiListing (finListing c) (fun _ => levelBoundedSlotSignatureExecutableListing k)
      (fun _ => levelBoundedSlotSignatureZero k))
    (fun word => ∀ i, 0 < (word i).val.size ∧
      (word i).val.markCount + (word i).val.childCount + bitValue (word i).val.absorbed ≤ (word i).val.size)
end
section

def levelSlotSignatureWordList {k c : Nat} (word : LevelSlotSignatureWord k c) : List LevelSlotSignature :=
  List.ofFn (fun i => (word.val i).val)
end
section

def levelSlotRecursiveConeStratumSum (parentSize mu chi ordinaryCount : Nat) (parentReturn : Bool) (c : Nat)
    {childBudget : Nat} (target : LevelFiniteRefinedKey parentSize childBudget)
    (coefficients : ∀ word : LevelSlotSignatureWord parentSize c,
      ∀ i, LevelSlotRecursiveKey (word.val i).val → Nat) : Nat :=
  ((levelSlotSignatureWordExecutableListing parentSize c).elements.map (fun word =>
    levelCompleteSlotLabelFactor mu chi ordinaryCount parentReturn (levelSlotSignatureWordList word) *
    levelSlotRecursiveCoefficientConvolution (fun i => (word.val i).val)
      (levelSlotRecursiveFreeCount parentSize (fun i => (word.val i).val))
      (levelSlotRecursiveResidualReturn parentReturn (fun i => (word.val i).val)) target (coefficients word))).sum
end
section

def levelSlotRecursiveConeStratumCoefficient (parentSize mu chi ordinaryCount : Nat) (parentReturn : Bool) (c : Nat)
    {childBudget : Nat} (target : LevelFiniteRefinedKey parentSize childBudget)
    (coefficients : ∀ word : LevelSlotSignatureWord parentSize c,
      ∀ i, LevelSlotRecursiveKey (word.val i).val → Nat) : Nat :=
  levelSlotRecursiveConeStratumSum parentSize mu chi ordinaryCount parentReturn c target coefficients / Factorial c
end
section

def levelSlotRecursiveCompleteOuterCoefficient (parentSize mu chi : Nat) (parentReturn : Bool)
    {childBudget : Nat} (target : LevelFiniteRefinedKey parentSize childBudget)
    (coefficients : ∀ c : Fin (parentSize + 1), ∀ word : LevelSlotSignatureWord parentSize c.val,
      ∀ i, LevelSlotRecursiveKey (word.val i).val → Nat) : Nat :=
  ((finListing (parentSize + 1)).elements.map (fun c =>
    levelSlotRecursiveConeStratumCoefficient parentSize mu chi (parentSize - mu - chi - bitValue parentReturn)
      parentReturn c.val target (coefficients c))).sum
end
section

def levelSlotRecursiveMarkBudget (signature : LevelSlotSignature) : Nat :=
  signature.markCount - bitValue (levelSlotRootMarkFlag signature.rootColor)
end
section

theorem level_slot_signature_word_recursive_decrease {k c : Nat} (word : LevelSlotSignatureWord k c) (i : Fin c) : (word.val i).val.size - 1 < k := by sorry
end
section

def levelRefinedNativeCoefficient (parentSize mu chi : Nat) (parentReturn : Bool)
    (target : LevelFiniteRefinedKey parentSize chi) : Nat :=
  if mu + chi + bitValue parentReturn ≤ parentSize then
    levelSlotRecursiveCompleteOuterCoefficient parentSize mu chi parentReturn target
      (fun _ word i key => levelRefinedNativeCoefficient ((word.val i).val.size - 1)
        (levelSlotRecursiveMarkBudget (word.val i).val) (levelSlotRecursiveChildBudget (word.val i).val)
        (word.val i).val.absorbed key)
  else 0
termination_by parentSize
decreasing_by exact level_slot_signature_word_recursive_decrease word i
end
section

def levelRefinedNativeMarginal (parentSize mu chi : Nat) (parentReturn : Bool)
    (selected : LevelFiniteRefinedKey parentSize chi → Bool) : Nat :=
  ((levelFiniteRefinedKeyExecutableListing parentSize chi).elements.map
    (fun key => if selected key then levelRefinedNativeCoefficient parentSize mu chi parentReturn key else 0)).sum
end
section

def levelRefinedNativeFullReturnCoordinateCoefficient (parentSize mu chi : Nat) (parentReturn : Bool)
    (target : LevelFiniteRefinedKey parentSize chi) : Nat :=
  levelRefinedNativeMarginal parentSize mu chi parentReturn (levelNativeFullReturnCoordinateKeyCheck parentSize chi target)
end
section

def levelRelativeChildFullDegreeSupportCheck {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) : Bool :=
  (levelBoundedDegreeShotListing parentSize).elements.all
    (fun tag => decide (tag.1.val + bitValue tag.2 ≤ parentSize) || decide ((key.2.1 tag).val = 0))
end
section

def levelFullKeyNativeRecursiveFactor (parentSize mu chi : Nat) (parentReturn : Bool)
    (key : LevelFiniteRefinedKey parentSize chi) : Nat :=
  if levelRelativeChildFullDegreeSupportCheck key then
    levelRefinedNativeFullReturnCoordinateCoefficient parentSize mu chi parentReturn (levelFiniteFullReturnCoordinateKey key)
  else 0
end
section

def levelFullKeyNativeRecursiveCoefficients (parentSize : Nat) :
    ∀ c : Fin (parentSize + 1), ∀ word : LevelSlotSignatureWord parentSize c.val,
      ∀ i, LevelSlotRecursiveKey (word.val i).val → Nat :=
  fun _ word i key => levelFullKeyNativeRecursiveFactor ((word.val i).val.size - 1)
    (levelSlotRecursiveMarkBudget (word.val i).val) (levelSlotRecursiveChildBudget (word.val i).val)
    (word.val i).val.absorbed key
end
section

def levelCorrectedFullKeyRecursiveMasterCoefficient (parentSize mu chi : Nat) (parentReturn : Bool)
    (target : LevelFiniteRefinedKey parentSize chi) : Nat :=
  if mu + chi + bitValue parentReturn ≤ parentSize then
    ((levelFiniteRefinedKeyExecutableListing parentSize chi).elements.map (fun key =>
      if levelNativeFullReturnCoordinateKeyCheck parentSize chi target key then
        levelSlotRecursiveCompleteOuterCoefficient parentSize mu chi parentReturn key
          (levelFullKeyNativeRecursiveCoefficients parentSize)
      else 0)).sum
  else 0
end
section
variable {V : Type u} {h : V} {seeds : V → Prop} {ret : Option V}
noncomputable def levelMarkedFlatGraphListing (listing : FiniteListing V) (h : V) (seeds : V → Prop) (ret : Option V) :
    FiniteListing (LevelMarkedFlatGraph V h seeds ret) :=
  subtypeListing (relationListing listing.elements listing.complete) (fun E => LevelMarkedFlatSpec E h seeds ret)
end
section
variable {V : Type u}
theorem level_closed_tables_full_key_recursive_master_source (listing : FiniteListing V) {h : V} {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks
    children ret) (target : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) : finiteCardinality ⟨subtypeListing
    (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret) (LevelFullReturnCoordinateInputSelection listing h children ret target)⟩ =
    levelCorrectedFullKeyRecursiveMasterCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome target
    := by sorry
end
end PublicationFinalTowers

/-! Principal LayerDP claims with all mathematical inputs exposed. -/
section PublicationFinalLayerDP
set_option autoImplicit false
universe p z q c d e f r s t
open Classical
section
variable {C : Type u}
abbrev LayerPlainProductionLookup (focus : C → Option C) :=
  ∀ cache : LayerPlainProductionCacheData C, LayerPlainProductionCacheValid focus cache →
    (Nat × Nat × Bool) → Int
end
section
variable {C : Type u} {F : Type w}
def layerNumericPacketTransition (plain single late : Nat) (returnPresent : Bool)
    (fresh : LayerFreshPacketCounts) (continuation : LayerPlainRegimeSummary → Int) : Int :=
  weightedTableObservation (layerConePickerGroups plain single late) (fun cone =>
    weightedTableObservation (layerReturnPickerTable returnPresent) (fun ret =>
      AlternatingSign (layerFreshPacketPinned fresh) *
        continuation (layerPlainPacketSummary cone fresh
          (layerReturnPacketPrevious ret) (layerReturnPacketOlder ret) ret.snd.snd)))
end
section
variable {C : Type u} {F : Type}
def layerPlainProductionCacheIncoming [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (continuation : LayerPlainRegimeSummary → Int) : Int :=
  let kinds := layerPlainProductionCacheConeKinds cones focus cache chosen
  ((numericPopulationRowListing fresh layerOutgoingCellClasses).elements.map (fun row =>
    (numericSequentialMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val : Int) *
      layerNumericPacketTransition
        (layerConePickerKindCount .plain kinds) (layerConePickerKindCount .single kinds)
        (layerConePickerKindCount .late kinds) pickedReturn (fun code => (row.val code).val)
        continuation)).sum
end
section
variable {C : Type u}
def layerPlainProductionShiftLookup (offset key : Nat × Nat × Bool)
    (lookup : (Nat × Nat × Bool) → Int) : Int :=
  if offset.fst ≤ key.fst ∧ offset.snd.fst ≤ key.snd.fst then
    let direct := key.fst - offset.fst
    let indegree := key.snd.fst - offset.snd.fst
    if offset.snd.snd then
      if key.snd.snd then lookup (direct, indegree, false) + lookup (direct, indegree, true) else 0
    else lookup (direct, indegree, key.snd.snd)
  else 0
end
section
variable {C : Type u}
def layerPlainProductionClassLookupStep [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary) (continuation : LayerPlainProductionLookup focus)
    (key : Nat × Nat × Bool) : Int :=
  weightedTableObservation (layerPlainProductionBothCacheTable cache summary) (fun outcome =>
    let transition := layerPlainProductionClassTransition cache chosen fresh pickedReturn summary outcome
    layerPlainProductionShiftLookup transition.snd key
      (continuation transition.fst
        (layer_plain_class_transition_valid focus cache valid chosen fresh pickedReturn legal summary outcome)))
end
section
variable {C : Type u}
def layerPlainProductionRecordLookupStep [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (record : LayerPlainProductionRecord cones focus cache)
    (continuation : LayerPlainProductionLookup focus) (key : Nat × Nat × Bool) : Int :=
  let chosen := record.val.fst.fst
  let fresh := record.val.snd.val
  let pickedReturn := record.val.fst.snd
  let legal := layer_plain_cache_record_legal cones focus cache record
  if layerPlainProductionCacheFirstCheck cones cache = true then
    let transition := layerPlainProductionInitialTransition cones cache chosen fresh pickedReturn
    layerPlainProductionShiftLookup transition.snd key
      (continuation transition.fst
        (layer_plain_cache_next_valid focus cache valid chosen fresh (fun _ => 0) pickedReturn legal))
  else
    layerPlainProductionCacheIncoming cones focus cache chosen fresh pickedReturn (fun summary =>
      layerPlainProductionClassLookupStep cones focus cache valid chosen fresh pickedReturn legal summary continuation key)
end
section
variable {C : Type u}
def layerPlainProductionPrunedLookupStep [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (lookup : LayerPlainProductionLookup focus) (key : Nat × Nat × Bool) : Int :=
  ((layerPlainProductionRecordListing cones focus cache).elements.map (fun record =>
    if layerPlainProductionFedRecordCheck cones focus cache record.val = true then
      (Binomial cache.unplacedPhysical record.val.snd.val : Int) *
        layerPlainProductionRecordLookupStep cones focus cache valid record lookup key
    else 0)).sum
end
section
variable {C : Type u}
def layerPlainProductionZeroLookup (cones : FiniteListing C) (cache : LayerPlainProductionCacheData C)
    (key : Nat × Nat × Bool) : Int :=
  if layerPlainProductionCacheTerminalCheck cones cache = true then
    weightedTableLookup (layerPlainProductionCacheTerminalTable cache) key
  else 0
end
section
variable {C : Type u}
def layerPlainProductionRecursiveLookup [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (key : Nat × Nat × Bool) : Int :=
  layerPlainProductionZeroLookup cones cache key +
    layerPlainProductionPrunedLookupStep cones focus cache valid
      (fun child childValid leaf =>
        if smaller : layerPlainProductionCacheRemaining cones child <
            layerPlainProductionCacheRemaining cones cache then
          layerPlainProductionRecursiveLookup cones focus child childValid leaf
        else 0) key
termination_by layerPlainProductionCacheRemaining cones cache
decreasing_by exact smaller
end
section
variable {C : Type u}
def LayerPlainProductionTableExact [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (table : FiniteWeightedTable (Nat × Nat × Bool)) : Prop :=
  ∀ key, weightedTableLookup table key = layerPlainProductionRecursiveLookup cones focus cache valid key
end
section
variable {C : Type u}
def LayerPlainProductionMemoValid [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (memo : LayerPlainProductionMemo focus) : Prop :=
  ∀ entry, entry ∈ memo → LayerPlainProductionTableExact cones focus entry.cache entry.valid entry.table
end
section
variable {C : Type u}
theorem layer_plain_memo_evaluate_exact [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b)) (cache :
    LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) (memo : LayerPlainProductionMemo focus) (memoValid : LayerPlainProductionMemoValid cones
    focus memo) : LayerPlainProductionTableExact cones focus cache valid (layerPlainProductionMemoEvaluate cones focus cache valid memo).fst ∧ LayerPlainProductionMemoValid cones
    focus (layerPlainProductionMemoEvaluate cones focus cache valid memo).snd := by sorry
end
section

abbrev LayerRefinedProductionClasses := List ((Nat × Bool) × Nat)
end
section
variable {C : Type u}
structure LayerRefinedProductionCacheData (C : Type u) where
  previousCones : C → Bool
  olderCones : C → Bool
  previousPhysical : Nat
  olderPhysical : LayerRefinedProductionClasses
  unplacedPhysical : Nat
  returnStatus : Nat
end
section

def LayerRefinedProductionClassReturnSupport (classes : LayerRefinedProductionClasses)
    (returnStatus : Nat) : Prop :=
  ∀ entry, entry ∈ classes → 0 < entry.snd → entry.fst.snd = true → returnStatus = 2
end
section

def LayerRefinedProductionClassesBounded (classes : LayerRefinedProductionClasses) (cap : Nat) : Prop :=
  ∀ entry, entry ∈ classes → entry.fst.fst ≤ cap
end
section

def LayerRefinedProductionClassesPositive (classes : LayerRefinedProductionClasses) : Prop :=
  ∀ entry, entry ∈ classes → 0 < entry.snd
end
section

def LayerRefinedProductionClassesUnique (classes : LayerRefinedProductionClasses) : Prop :=
  classes.Pairwise (fun first second => first.fst ≠ second.fst)
end
section

def layerRefinedProductionClassWeightedTotal (classes : LayerRefinedProductionClasses)
    (weight : Nat × Bool → Nat) : Nat :=
  (classes.map (fun entry => entry.snd * weight entry.fst)).sum
end
section

def layerRefinedProductionPlainCounts (classes : LayerRefinedProductionClasses)
    (positive : Bool) : Nat :=
  layerRefinedProductionClassWeightedTotal classes
    (fun tag => if (tag.fst != 0) = positive then 1 else 0)
end
section
variable {C : Type u}
def layerRefinedProductionCachePlain (cache : LayerRefinedProductionCacheData C) :
    LayerPlainProductionCacheData C where
  previousCones := cache.previousCones
  olderCones := cache.olderCones
  previousPhysical := cache.previousPhysical
  olderPhysical := layerRefinedProductionPlainCounts cache.olderPhysical
  unplacedPhysical := cache.unplacedPhysical
  returnStatus := cache.returnStatus
end
section
variable {C : Type u}
def layerRefinedProductionCacheRemaining (cones : FiniteListing C)
    (cache : LayerRefinedProductionCacheData C) : Nat :=
  layerPlainProductionCacheRemaining cones (layerRefinedProductionCachePlain cache)
end
section
variable {C : Type u}
structure LayerRefinedProductionCacheValid (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C) : Prop where
  plain : LayerPlainProductionCacheValid focus (layerRefinedProductionCachePlain cache)
  positive : LayerRefinedProductionClassesPositive cache.olderPhysical
  unique : LayerRefinedProductionClassesUnique cache.olderPhysical
  returnSupport : LayerRefinedProductionClassReturnSupport cache.olderPhysical cache.returnStatus
  remainingBound : layerRefinedProductionCacheRemaining cones cache ≤ ownerWidth
  degreeBound : LayerRefinedProductionClassesBounded cache.olderPhysical
    (ownerWidth - layerRefinedProductionCacheRemaining cones cache)
end
section
variable {C : Type u}
abbrev LayerRefinedProductionOutputKey := (Nat × Nat × Bool) × LayerRefinedProductionClasses
end
section
variable {C : Type u}
structure LayerRefinedProductionMemoEntry (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) where
  cache : LayerRefinedProductionCacheData C
  valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache
  table : FiniteWeightedTable LayerRefinedProductionOutputKey
end
section
variable {C : Type u}
abbrev LayerRefinedProductionMemo (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat) :=
  List (LayerRefinedProductionMemoEntry cones focus ownerWidth)
end
section
variable {V : Type u} {I : Type w} {O : Type q}
def layerRefinedProductionClassHistogram (classes : LayerRefinedProductionClasses)
    (output : Nat × Bool) : Nat :=
  (classes.map (fun entry => if entry.fst = output then entry.snd else 0)).sum
end
section
variable {C : Type u}
noncomputable def layerRefinedProductionOutputTest (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) (output : LayerRefinedProductionOutputKey) : Int :=
  if output.fst = key then
    if layerRefinedProductionClassHistogram output.snd = histogram then 1 else 0
  else 0
end
section
variable {C : Type u}
abbrev LayerRefinedProductionDescendingChild (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (parent : LayerRefinedProductionCacheData C) :=
  {data : LayerRefinedProductionCacheData C × (Nat × Nat × Bool) //
    LayerRefinedProductionCacheValid cones focus ownerWidth data.fst ∧
      layerRefinedProductionCacheRemaining cones data.fst < layerRefinedProductionCacheRemaining cones parent}
end
section
variable {C : Type u}
structure LayerRefinedProductionCacheKey where
  previousMask : List Bool
  olderMask : List Bool
  previousPhysical : Nat
  olderPhysical : LayerRefinedProductionClasses
  unplacedPhysical : Nat
  returnStatus : Nat
deriving DecidableEq
end
section
variable {C : Type u}
def layerRefinedProductionEncodeCache (cones : FiniteListing C)
    (cache : LayerRefinedProductionCacheData C) : LayerRefinedProductionCacheKey :=
  ⟨cones.elements.map cache.previousCones, cones.elements.map cache.olderCones,
    cache.previousPhysical, cache.olderPhysical, cache.unplacedPhysical, cache.returnStatus⟩
end
section
variable {C : Type u}
theorem layer_refined_production_encode_cache_injective (cones : FiniteListing C) (first second : LayerRefinedProductionCacheData C) (same : layerRefinedProductionEncodeCache cones
    first = layerRefinedProductionEncodeCache cones second) : first = second := by sorry
end
section
variable {C : Type u}
def layerRefinedProductionCacheDecidableEq (cones : FiniteListing C) :
    DecidableEq (LayerRefinedProductionCacheData C) := fun first second =>
  if same : layerRefinedProductionEncodeCache cones first = layerRefinedProductionEncodeCache cones second then
    isTrue (layer_refined_production_encode_cache_injective cones first second same)
  else isFalse (fun equal => same (congrArg (layerRefinedProductionEncodeCache cones) equal))
end
section
variable {C : Type u}
def layerRefinedProductionDescendingChildDecidableEq (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (parent : LayerRefinedProductionCacheData C) :
    DecidableEq (LayerRefinedProductionDescendingChild cones focus ownerWidth parent) := by
  letI := layerRefinedProductionCacheDecidableEq cones
  infer_instance
end
section
variable {C : Type u}
structure LayerProductionIncomingGuard (physical : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) : Prop where
  previousTargets : summary.previousTargets ≤ physical
  olderTargets : summary.olderTargets ≤ physical
  previousReturn : summary.previousReturn = true → pickedReturn = true
  olderReturn : summary.olderReturn = true → pickedReturn = true
  direct : summary.direct ≤ physical + bitValue pickedReturn
  returnDirect : summary.returnDirect ≤ bitValue pickedReturn
end
section
variable {C : Type u} {F : Type w} {V : Type u}
abbrev LayerRefinedProductionClassKey := List ((Nat × Bool) × Nat) × Nat
end
section
variable {C : Type u}
def layerRefinedProductionCacheNext (old : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (merged : LayerRefinedProductionClasses)
    (pickedReturn : Bool) : LayerRefinedProductionCacheData C where
  previousCones := chosen
  olderCones c := old.previousCones c || old.olderCones c
  previousPhysical := fresh
  olderPhysical := merged
  unplacedPhysical := old.unplacedPhysical - fresh
  returnStatus := if pickedReturn then 2 else old.returnStatus
end
section
variable {C : Type u}
def layerRefinedProductionClassTransition (cache : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (outcome : LayerRefinedProductionClassKey) :
    LayerRefinedProductionCacheData C × (Nat × Nat × Bool) :=
  (layerRefinedProductionCacheNext cache chosen fresh outcome.fst pickedReturn,
    (summary.direct, outcome.snd, summary.returnDirect != 0))
end
section
variable {C : Type u} {F : Type w} {V : Type u}
abbrev LayerRefinedProductionDegreeCell (targets : Nat) (oldShot eligible : Bool) :=
  {cell : Fin (targets + 1) × Bool //
    cell.snd = true → oldShot = false ∧ eligible = true}
end
section
variable {C : Type u} {F : Type w} {V : Type u}
def layerRefinedProductionDegreeCellListing (targets : Nat) (oldShot eligible : Bool) :
    FiniteListing (LayerRefinedProductionDegreeCell targets oldShot eligible) :=
  computableSubtypeListing (productListing (finListing (targets + 1)) boolListing) _
end
section
variable {C : Type u} {F : Type w} {V : Type u}
abbrev LayerRefinedProductionDegreeRow (total targets : Nat) (oldShot eligible : Bool) :=
  NumericPopulationRow total (layerRefinedProductionDegreeCellListing targets oldShot eligible)
end
section
variable {C : Type u} {F : Type w} {V : Type u}
def layerRefinedProductionDegreeCellClass (oldDegree : Nat) (oldShot : Bool)
    {targets : Nat} {eligible : Bool}
    (cell : LayerRefinedProductionDegreeCell targets oldShot eligible) : Nat × Bool :=
  (oldDegree + cell.val.fst.val, oldShot || cell.val.snd)
end
section
variable {C : Type u} {F : Type w} {V : Type u}
def layerRefinedProductionDegreeRowClasses (oldDegree : Nat) (total targets : Nat)
    (oldShot eligible : Bool) (row : LayerRefinedProductionDegreeRow total targets oldShot eligible) :
    List ((Nat × Bool) × Nat) :=
  (layerRefinedProductionDegreeCellListing targets oldShot eligible).elements.map
    (fun cell => (layerRefinedProductionDegreeCellClass oldDegree oldShot cell, (row.val cell).val))
end
section
variable {C : Type u} {F : Type w} {V : Type u}
def layerRefinedProductionDegreeRowShots (total targets : Nat) (oldShot eligible : Bool)
    (row : LayerRefinedProductionDegreeRow total targets oldShot eligible) : Nat :=
  ((layerRefinedProductionDegreeCellListing targets oldShot eligible).elements.map
    (fun cell => bitValue cell.val.snd * (row.val cell).val)).sum
end
section
variable {C : Type u} {F : Type w} {V : Type u}
def layerRefinedProductionDegreeCellWeight {targets : Nat} {oldShot eligible : Bool}
    (cell : LayerRefinedProductionDegreeCell targets oldShot eligible) : Nat :=
  Binomial targets cell.val.fst.val
end
section
variable {C : Type u} {F : Type w} {V : Type u}
def layerRefinedProductionDegreeRowWeight (total targets : Nat) (oldShot eligible : Bool)
    (row : LayerRefinedProductionDegreeRow total targets oldShot eligible) : Nat :=
  numericSequentialMultinomial total
    (numericPopulationParts total (layerRefinedProductionDegreeCellListing targets oldShot eligible) row).val *
      ((layerRefinedProductionDegreeCellListing targets oldShot eligible).elements.map
        (fun cell => layerRefinedProductionDegreeCellWeight cell ^ (row.val cell).val)).prod
end
section
variable {C : Type u} {F : Type w} {V : Type u}
def layerRefinedProductionDegreeRows (total targets : Nat) (oldShot eligible : Bool) :
    FiniteListing (LayerRefinedProductionDegreeRow total targets oldShot eligible) :=
  numericPopulationRowListing total (layerRefinedProductionDegreeCellListing targets oldShot eligible)
end
section
variable {C : Type u} {F : Type w} {V : Type u}
def layerRefinedProductionDegreeClassTable (oldDegree : Nat) (total targets : Nat)
    (oldShot eligible : Bool) : FiniteWeightedTable LayerRefinedProductionClassKey :=
  weightedTableCompact ((layerRefinedProductionDegreeRows total targets oldShot eligible).elements.map
    (fun row => ((layerRefinedProductionDegreeRowClasses oldDegree total targets oldShot eligible row,
      layerRefinedProductionDegreeRowShots total targets oldShot eligible row),
      (layerRefinedProductionDegreeRowWeight total targets oldShot eligible row : Int))))
end
section

def layerRefinedProductionJoinClassKeys
    (first second : LayerRefinedProductionClassKey) : LayerRefinedProductionClassKey :=
  (first.fst ++ second.fst, first.snd + second.snd)
end
section

def layerRefinedProductionClassesRawTable (targets : Nat) (eligible : Bool) :
    LayerRefinedProductionClasses → FiniteWeightedTable LayerRefinedProductionClassKey
  | [] => [(([], 0), 1)]
  | entry :: rest =>
    weightedTableBind
      (layerRefinedProductionDegreeClassTable entry.fst.fst entry.snd targets entry.fst.snd eligible)
      (fun first => weightedTablePushforward (layerRefinedProductionJoinClassKeys first)
        (layerRefinedProductionClassesRawTable targets eligible rest))
end
section

def layerRefinedProductionClassesTable (targets : Nat) (eligible : Bool)
    (classes : LayerRefinedProductionClasses) : FiniteWeightedTable LayerRefinedProductionClassKey :=
  weightedTableCompact (layerRefinedProductionClassesRawTable targets eligible classes)
end
section

def layerRefinedProductionBothClassesTable (previous older : LayerRefinedProductionClasses)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool) :
    FiniteWeightedTable LayerRefinedProductionClassKey :=
  weightedTableCompact (weightedTableBind
    (layerRefinedProductionClassesTable previousTargets previousReturn previous)
    (fun first => weightedTablePushforward (layerRefinedProductionJoinClassKeys first)
      (layerRefinedProductionClassesTable olderTargets olderReturn older)))
end
section

def layerRefinedProductionDropZeroClasses (classes : LayerRefinedProductionClasses) :
    LayerRefinedProductionClasses :=
  classes.filter (fun entry => entry.snd != 0)
end
section
variable {F : Type w}
abbrev LayerEscapeClass (cap : Nat) := Fin (cap + 1) × Bool
end
section
variable {F : Type w}
def layerEscapeClassListing (cap : Nat) : FiniteListing (LayerEscapeClass cap) :=
  productListing (finListing (cap + 1)) boolListing
end
section
variable {F : Type w}
def layerEscapeTagBefore {cap : Nat} (tag : LayerEscapeClass cap) : Nat × Bool := (tag.fst.val, tag.snd)
end
section

def layerRefinedProductionRawCanonicalClasses (cap : Nat) (classes : LayerRefinedProductionClasses) :
    LayerRefinedProductionClasses :=
  (layerEscapeClassListing cap).elements.map (fun tag =>
    (layerEscapeTagBefore tag, layerRefinedProductionClassHistogram classes (layerEscapeTagBefore tag)))
end
section

def layerRefinedProductionCanonicalClasses (cap : Nat)
    (classes : LayerRefinedProductionClasses) : LayerRefinedProductionClasses :=
  layerRefinedProductionDropZeroClasses (layerRefinedProductionRawCanonicalClasses cap classes)
end
section

def layerRefinedProductionCanonicalClassKey (cap : Nat) (key : LayerRefinedProductionClassKey) :
    LayerRefinedProductionClassKey := (layerRefinedProductionCanonicalClasses cap key.fst, key.snd)
end
section

def layerRefinedProductionCanonicalBothClassesTable (cap : Nat)
    (previous older : LayerRefinedProductionClasses)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool) :
    FiniteWeightedTable LayerRefinedProductionClassKey :=
  weightedTableCompact (weightedTablePushforward
    (layerRefinedProductionCanonicalClassKey (cap + max previousTargets olderTargets))
    (layerRefinedProductionBothClassesTable previous older
      previousTargets olderTargets previousReturn olderReturn))
end
section

def layerRefinedProductionPreviousClasses (previous : Nat) : LayerRefinedProductionClasses :=
  if previous = 0 then [] else [((0, false), previous)]
end
section
variable {C : Type u}
def layerRefinedProductionCacheClassTable (cones : FiniteListing C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C) (previousTargets olderTargets : Nat)
    (previousReturn olderReturn : Bool) : FiniteWeightedTable LayerRefinedProductionClassKey :=
  layerRefinedProductionCanonicalBothClassesTable
    (ownerWidth - layerRefinedProductionCacheRemaining cones cache)
    (layerRefinedProductionPreviousClasses cache.previousPhysical) cache.olderPhysical
    previousTargets olderTargets previousReturn olderReturn
end
section
variable {C : Type u} {F : Type w}
def layerRefinedProductionFixedChildCap (cones : FiniteListing C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C) (chosen : C → Bool) (fresh : Nat)
    (pickedReturn : Bool) : Nat :=
  ownerWidth - layerRefinedProductionCacheRemaining cones
    (layerRefinedProductionCacheNext cache chosen fresh [] pickedReturn)
end
section
variable {C : Type u} {F : Type w}
def layerRefinedProductionFixedChildClassTable (cones : FiniteListing C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C) (chosen : C → Bool) (fresh : Nat)
    (pickedReturn : Bool) (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool) :
    FiniteWeightedTable LayerRefinedProductionClassKey :=
  weightedTableCompact (weightedTablePushforward
    (layerRefinedProductionCanonicalClassKey
      (layerRefinedProductionFixedChildCap cones ownerWidth cache chosen fresh pickedReturn))
    (layerRefinedProductionCacheClassTable cones ownerWidth cache
      previousTargets olderTargets previousReturn olderReturn))
end
section
variable {C : Type u}
theorem layer_refined_production_cache_next_decreases (cones : FiniteListing C) (focus : C → Option C) (cache : LayerRefinedProductionCacheData C) (chosen : C → Bool) (fresh : Nat)
    (merged : LayerRefinedProductionClasses) (pickedReturn : Bool) (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache) chosen fresh
    pickedReturn) : layerRefinedProductionCacheRemaining cones (layerRefinedProductionCacheNext cache chosen fresh merged pickedReturn) < layerRefinedProductionCacheRemaining cones
    cache := by sorry
end
section
variable {K : Type u} {J : Type w}
def WeightedTableKeyProperty (allowed : K → Prop) (table : FiniteWeightedTable K) : Prop :=
  ∀ entry, entry ∈ table → allowed entry.fst
end
section
variable {C : Type u}
theorem layer_refined_production_fixed_child_table_valid (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C) (valid :
    LayerRefinedProductionCacheValid cones focus ownerWidth cache) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) (legal : LayerPlainProductionSelectionSpec focus
    (layerRefinedProductionCachePlain cache) chosen fresh pickedReturn) (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool) (previousBound : previousTargets ≤
    layerPlainProductionSelectedSize cones chosen fresh pickedReturn) (olderBound : olderTargets ≤ layerPlainProductionSelectedSize cones chosen fresh pickedReturn)
    (previousEligible : previousReturn = true → pickedReturn = true) (olderEligible : olderReturn = true → pickedReturn = true) : WeightedTableKeyProperty (fun key =>
    LayerRefinedProductionCacheValid cones focus ownerWidth (layerRefinedProductionCacheNext cache chosen fresh key.fst pickedReturn)) (layerRefinedProductionFixedChildClassTable
    cones ownerWidth cache chosen fresh pickedReturn previousTargets olderTargets previousReturn olderReturn) := by sorry
end
section
variable {C : Type u}
def layerRefinedProductionClassChild (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary)
    (guard : LayerProductionIncomingGuard ((cones.elements.filter chosen).length + fresh)
      pickedReturn summary)
    (entry : {entry : LayerRefinedProductionClassKey × Int //
      entry ∈ layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
        summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn}) :
    LayerRefinedProductionDescendingChild cones focus ownerWidth cache := by
  have previousBound : summary.previousTargets ≤
      layerPlainProductionSelectedSize cones chosen fresh pickedReturn :=
    Nat.le_trans guard.previousTargets (Nat.le_add_right _ _)
  have olderBound : summary.olderTargets ≤
      layerPlainProductionSelectedSize cones chosen fresh pickedReturn :=
    Nat.le_trans guard.olderTargets (Nat.le_add_right _ _)
  exact ⟨layerRefinedProductionClassTransition cache chosen fresh pickedReturn summary entry.val.fst,
    layer_refined_production_fixed_child_table_valid cones focus ownerWidth cache valid
      chosen fresh pickedReturn legal summary.previousTargets summary.olderTargets
      summary.previousReturn summary.olderReturn previousBound olderBound
      guard.previousReturn guard.olderReturn entry.val entry.property,
    layer_refined_production_cache_next_decreases cones focus cache chosen fresh entry.val.fst.fst
      pickedReturn legal⟩
end
section
variable {C : Type u}
def layerRefinedProductionClassChildTable (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary)
    (guard : LayerProductionIncomingGuard ((cones.elements.filter chosen).length + fresh)
      pickedReturn summary) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth cache) :=
  (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
    summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn).attach.map
    (fun entry =>
      (layerRefinedProductionClassChild cones focus ownerWidth cache valid chosen fresh pickedReturn
        legal summary guard entry, entry.val.snd))
end
section
variable {C : Type u}
theorem layer_plain_production_incoming_table_guard [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (chosen : C → Bool)
    (fresh : Nat) (pickedReturn : Bool) : WeightedTableKeyProperty (LayerProductionIncomingGuard ((cones.elements.filter chosen).length + fresh) pickedReturn)
    (layerPlainProductionIncomingTable cones focus cache chosen fresh pickedReturn) := by sorry
end
section
variable {C : Type u}
def layerRefinedProductionIncomingChildTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth cache) :=
  let incoming := layerPlainProductionIncomingTable cones focus (layerRefinedProductionCachePlain cache)
    chosen fresh pickedReturn
  weightedTableBind (incoming.attach.map (fun entry => (entry, entry.val.snd))) (fun entry =>
    layerRefinedProductionClassChildTable cones focus ownerWidth cache valid chosen fresh pickedReturn
      legal entry.val.fst
      (layer_plain_production_incoming_table_guard cones focus (layerRefinedProductionCachePlain cache)
        chosen fresh pickedReturn entry.val entry.property))
end
section
variable {C : Type u}
def layerRefinedProductionCompactIncomingChildTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth cache) :=
  letI := layerRefinedProductionDescendingChildDecidableEq cones focus ownerWidth cache
  weightedTableCompact (layerRefinedProductionIncomingChildTable cones focus ownerWidth cache valid
    chosen fresh pickedReturn legal)
end
section
variable {C : Type u} {F : Type}
def layerRefinedProductionInitialTransition (cones : FiniteListing C)
    (cache : LayerRefinedProductionCacheData C) (chosen : C → Bool)
    (fresh : Nat) (pickedReturn : Bool) :
    LayerRefinedProductionCacheData C × (Nat × Nat × Bool) :=
  (layerRefinedProductionCacheNext cache chosen fresh [] pickedReturn,
    (layerPlainProductionSelectedSize cones chosen fresh pickedReturn, 0, pickedReturn))
end
section
variable {C : Type u} {F : Type}
theorem layer_refined_production_initial_child_valid (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C) (valid :
    LayerRefinedProductionCacheValid cones focus ownerWidth cache) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) (legal : LayerPlainProductionSelectionSpec focus
    (layerRefinedProductionCachePlain cache) chosen fresh pickedReturn) : LayerRefinedProductionCacheValid cones focus ownerWidth (layerRefinedProductionInitialTransition cones
    cache chosen fresh pickedReturn).fst := by sorry
end
section
variable {C : Type u} {F : Type}
def layerRefinedProductionInitialChild (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn) : LayerRefinedProductionDescendingChild cones focus ownerWidth cache :=
  ⟨layerRefinedProductionInitialTransition cones cache chosen fresh pickedReturn,
    layer_refined_production_initial_child_valid cones focus ownerWidth cache valid chosen fresh
      pickedReturn legal,
    layer_refined_production_cache_next_decreases cones focus cache chosen fresh [] pickedReturn legal⟩
end
section
variable {C : Type u}
def layerRefinedProductionRecordChildTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (record : LayerPlainProductionRecord cones focus (layerRefinedProductionCachePlain cache)) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth cache) :=
  let chosen := record.val.fst.fst
  let fresh := record.val.snd.val
  let pickedReturn := record.val.fst.snd
  let legal := layer_plain_cache_record_legal cones focus (layerRefinedProductionCachePlain cache) record
  if layerPlainProductionCacheFirstCheck cones (layerRefinedProductionCachePlain cache) = true then
    [(layerRefinedProductionInitialChild cones focus ownerWidth cache valid chosen fresh pickedReturn legal, 1)]
  else
    layerRefinedProductionCompactIncomingChildTable cones focus ownerWidth cache valid chosen fresh
      pickedReturn legal
end
section
variable {C : Type u}
def layerRefinedProductionWeightedRecordTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (cache : LayerRefinedProductionCacheData C) :
    FiniteWeightedTable (LayerPlainProductionRecord cones focus (layerRefinedProductionCachePlain cache)) :=
  (layerPlainProductionRecordListing cones focus (layerRefinedProductionCachePlain cache)).elements.map
    (fun record => (record, (Binomial cache.unplacedPhysical record.val.snd.val : Int)))
end
section
variable {C : Type u}
def layerRefinedProductionRawChildTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth cache) :=
  weightedTableBind (layerRefinedProductionWeightedRecordTable cones focus cache)
    (layerRefinedProductionRecordChildTable cones focus ownerWidth cache valid)
end
section
variable {C : Type u}
def layerRefinedProductionCompactChildTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth cache) :=
  letI := layerRefinedProductionDescendingChildDecidableEq cones focus ownerWidth cache
  weightedTableCompact (layerRefinedProductionRawChildTable cones focus ownerWidth cache valid)
end
section
variable {C : Type u}
def layerRefinedProductionOutputShift (offset : Nat × Nat × Bool)
    (output : LayerRefinedProductionOutputKey) : LayerRefinedProductionOutputKey :=
  (layerPlainKeyShift offset output.fst, output.snd)
end
section
variable {C : Type u}
def layerRefinedProductionCacheClasses (cache : LayerRefinedProductionCacheData C) :
    LayerRefinedProductionClasses :=
  layerRefinedProductionPreviousClasses cache.previousPhysical ++ cache.olderPhysical
end
section
variable {V : Type u}
def listNatMaximum : List Nat → Nat
  | [] => 0
  | n :: ns => max n (listNatMaximum ns)
end
section

def layerRefinedProductionClassDegreeCap (classes : LayerRefinedProductionClasses) : Nat :=
  listNatMaximum (classes.map (fun entry => entry.fst.fst))
end
section

def layerRefinedProductionEscapeForced (total : Nat) (shot : Bool) :
    LayerRefinedProductionClasses := [((1, shot), total)]
end
section

def layerRefinedProductionEscapeSplit (degree total : Nat) (shot : Bool) (picked : Nat) :
    LayerRefinedProductionClasses :=
  [((degree, shot), total - picked), ((degree + 1, shot), picked)]
end
section

def layerRefinedProductionEscapeClassTable (degree total : Nat) (shot : Bool) :
    FiniteWeightedTable LayerRefinedProductionClassKey :=
  if degree = 0 then [((layerRefinedProductionEscapeForced total shot, 0), 1)] else
    (finListing (total + 1)).elements.map (fun picked =>
      ((layerRefinedProductionEscapeSplit degree total shot picked.val, 0),
        (Binomial total picked.val : Int)))
end
section

def layerRefinedProductionEscapeRawTable :
    LayerRefinedProductionClasses → FiniteWeightedTable LayerRefinedProductionClassKey
  | [] => [(([], 0), 1)]
  | head :: tail => weightedTableBind
      (layerRefinedProductionEscapeClassTable head.fst.fst head.snd head.fst.snd)
      (fun first => weightedTablePushforward (layerRefinedProductionJoinClassKeys first)
        (layerRefinedProductionEscapeRawTable tail))
end
section

def layerRefinedProductionEscapeDictionary (cap : Nat) (classes : LayerRefinedProductionClasses) :
    FiniteWeightedTable LayerRefinedProductionClasses :=
  weightedTableCompact (weightedTablePushforward
    (fun key => layerRefinedProductionCanonicalClasses (cap + 1) key.fst)
    (layerRefinedProductionEscapeRawTable classes))
end
section
variable {C : Type u}
def layerRefinedProductionCacheTerminalDictionary (cache : LayerRefinedProductionCacheData C) :
    FiniteWeightedTable LayerRefinedProductionClasses :=
  layerRefinedProductionEscapeDictionary
    (layerRefinedProductionClassDegreeCap (layerRefinedProductionCacheClasses cache))
    (layerRefinedProductionCacheClasses cache)
end
section
variable {C : Type u}
def layerRefinedProductionCacheTerminalTable (cache : LayerRefinedProductionCacheData C) :
    FiniteWeightedTable LayerRefinedProductionOutputKey :=
  weightedTablePushforward (fun histogram => ((0, 0, false), histogram))
    (layerRefinedProductionCacheTerminalDictionary cache)
end
section

def layerRefinedProductionCanonicalizeClasses (classes : LayerRefinedProductionClasses) :
    LayerRefinedProductionClasses :=
  layerRefinedProductionCanonicalClasses (layerRefinedProductionClassDegreeCap classes) classes
end
section
variable {C : Type u}
def layerRefinedProductionFullTerminalClasses (cache : LayerRefinedProductionCacheData C)
    (physical : LayerRefinedProductionClasses) : LayerRefinedProductionClasses :=
  layerRefinedProductionCanonicalizeClasses
    (physical ++ if cache.returnStatus = 1 ∨ cache.returnStatus = 2 then [((1, false), 1)] else [])
end
section
variable {C : Type u}
def layerRefinedProductionFullTerminalTable (cache : LayerRefinedProductionCacheData C) :
    FiniteWeightedTable LayerRefinedProductionOutputKey :=
  weightedTableCompact (weightedTablePushforward
    (fun output => (output.fst, layerRefinedProductionFullTerminalClasses cache output.snd))
    (layerRefinedProductionCacheTerminalTable cache))
end
section
variable {C : Type u}
def layerRefinedProductionZeroTable (cones : FiniteListing C)
    (cache : LayerRefinedProductionCacheData C) : FiniteWeightedTable LayerRefinedProductionOutputKey :=
  if layerPlainProductionCacheTerminalCheck cones (layerRefinedProductionCachePlain cache) = true then
    layerRefinedProductionFullTerminalTable cache
  else []
end
section
variable {C : Type u} {F : Type}
def layerRefinedProductionRecursiveTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache) :
    FiniteWeightedTable LayerRefinedProductionOutputKey :=
  weightedTableCompact
    (layerRefinedProductionZeroTable cones cache ++
      weightedTableBind (layerRefinedProductionCompactChildTable cones focus ownerWidth cache valid)
        (fun child => weightedTablePushforward (layerRefinedProductionOutputShift child.val.snd)
          (layerRefinedProductionRecursiveTable cones focus ownerWidth child.val.fst child.property.1)))
termination_by layerRefinedProductionCacheRemaining cones cache
decreasing_by exact child.property.2
end
section
variable {C : Type u}
def LayerRefinedProductionTableExact [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (table : FiniteWeightedTable LayerRefinedProductionOutputKey) : Prop :=
  ∀ key histogram, weightedTableObservation table (layerRefinedProductionOutputTest key histogram) =
    weightedTableObservation (layerRefinedProductionRecursiveTable cones focus ownerWidth cache valid)
      (layerRefinedProductionOutputTest key histogram)
end
section
variable {C : Type u}
def LayerRefinedProductionMemoValid [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (memo : LayerRefinedProductionMemo cones focus ownerWidth) : Prop :=
  ∀ entry, entry ∈ memo → LayerRefinedProductionTableExact cones focus ownerWidth
    entry.cache entry.valid entry.table
end
section
variable {C : Type u}
def layerRefinedProductionChildRequests (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (parent : LayerRefinedProductionCacheData C)
    (query : LayerRefinedProductionDescendingChild cones focus ownerWidth parent →
      LayerRefinedProductionMemo cones focus ownerWidth →
        FiniteWeightedTable LayerRefinedProductionOutputKey × LayerRefinedProductionMemo cones focus ownerWidth) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth parent) →
      LayerRefinedProductionMemo cones focus ownerWidth →
        FiniteWeightedTable LayerRefinedProductionOutputKey × LayerRefinedProductionMemo cones focus ownerWidth
  | [], memo => ([], memo)
  | entry :: rest, memo =>
      let queried := query entry.fst memo
      let suffix := layerRefinedProductionChildRequests cones focus ownerWidth parent query rest queried.snd
      (weightedTableScale entry.snd
        (weightedTablePushforward (layerRefinedProductionOutputShift entry.fst.val.snd) queried.fst) ++
          suffix.fst, suffix.snd)
end
section
variable {C : Type u}
def layerRefinedProductionMemoFind (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C) :
    LayerRefinedProductionMemo cones focus ownerWidth → Option (FiniteWeightedTable LayerRefinedProductionOutputKey)
  | [] => none
  | entry :: rest =>
      if layerRefinedProductionEncodeCache cones entry.cache = layerRefinedProductionEncodeCache cones cache then
        some entry.table
      else layerRefinedProductionMemoFind cones focus ownerWidth cache rest
end
section
variable {C : Type u}
def layerRefinedProductionPrunedRawChildTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth cache) :=
  weightedTableBind (layerRefinedProductionWeightedRecordTable cones focus cache) (fun record =>
    if layerPlainProductionFedRecordCheck cones focus (layerRefinedProductionCachePlain cache) record.val = true then
      layerRefinedProductionRecordChildTable cones focus ownerWidth cache valid record
    else [])
end
section
variable {C : Type u}
def layerRefinedProductionPrunedChildTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth cache) :=
  letI := layerRefinedProductionDescendingChildDecidableEq cones focus ownerWidth cache
  weightedTableCompact (layerRefinedProductionPrunedRawChildTable cones focus ownerWidth cache valid)
end
section
variable {C : Type u}
def layerRefinedProductionPrunedMemoEvaluate [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (memo : LayerRefinedProductionMemo cones focus ownerWidth) :
    FiniteWeightedTable LayerRefinedProductionOutputKey × LayerRefinedProductionMemo cones focus ownerWidth :=
  match layerRefinedProductionMemoFind cones focus ownerWidth cache memo with
  | some table => (table, memo)
  | none =>
      let queried := layerRefinedProductionChildRequests cones focus ownerWidth cache
        (fun child nextMemo => layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth
          child.val.fst child.property.1 nextMemo)
        (layerRefinedProductionPrunedChildTable cones focus ownerWidth cache valid) memo
      let table := weightedTableCompact (layerRefinedProductionZeroTable cones cache ++ queried.fst)
      (table, ⟨cache, valid, table⟩ :: queried.snd)
termination_by layerRefinedProductionCacheRemaining cones cache
decreasing_by exact child.property.2
end
section
variable {C : Type u}
theorem layer_refined_production_pruned_memo_evaluate_exact [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache) (memo : LayerRefinedProductionMemo cones
    focus ownerWidth) (memoValid : LayerRefinedProductionMemoValid cones focus ownerWidth memo) : LayerRefinedProductionTableExact cones focus ownerWidth cache valid
    (layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth cache valid memo).fst ∧ LayerRefinedProductionMemoValid cones focus ownerWidth
    (layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth cache valid memo).snd := by sorry
end
section
variable {V : Type u}
noncomputable def allowedWord (P : V → Prop) (word : List V) (allowed : ∀ v, v ∈ word → P v) :
    List {v // P v} := word.attach.map (fun v => ⟨v.val, allowed v.val v.property⟩)
end
section

def layerProductionReadWord {A : Type u} (size : Nat) (word : List A) (width : word.length = size)
    (index : Fin size) : A := word[index.val]'(by rw [width]; exact index.isLt)
end
section

structure LayerProductionSourceInput (cones frees : Nat) where
  focusWord : List (Option (Fin cones))
  allowedWord : List Bool
  returnLabel : Option (Fin frees)
  focusWidth : focusWord.length = cones
  allowedWidth : allowedWord.length = cones
  acyclic : Acyclic (fun first second => layerProductionReadWord cones focusWord focusWidth first = some second)
end
section
variable {C : Type u} {F : Type w} {V : Type q}
noncomputable def levelAssemblyPlainKey (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : Nat × Nat × Bool :=
  (selectionSize (sumListing cones frees).elements data.direct,
    match ret with
      | none => 0
      | some r => selectionSize frees.elements (fun f => data.freeEdges f (.inr r)),
    match ret with
      | none => false
      | some r => decide (data.direct (.inr r)))
end
section
variable {C : Type u} {F : Type w}
noncomputable def levelFreePlainClass (data : LevelAssemblyData C F) (ret : Option F) (f : F) : Bool :=
  decide (∃ v, LevelPhysicalNode ret v ∧ data.freeEdges f v)
end
section
variable {C : Type u} {F : Type w}
noncomputable def levelPlainTerminalWeight (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : Nat :=
  2 ^ selectionSize frees.elements (fun f => levelFreePlainClass data ret f = true)
end
section
variable {C : Type u} {F : Type w}
noncomputable def fixedFocusAssemblyPlainWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (assembly : FixedFocusLevelAssembly forest allowed ret) : Int :=
  if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
    (levelPlainTerminalWeight frees assembly.val.val ret : Int) else 0
end
section
variable {C : Type u} {F : Type w}
noncomputable def levelAssemblyDataListing (cones : FiniteListing C) (frees : FiniteListing F) :
    FiniteListing (LevelAssemblyData C F) := by
  let records := productListing
    (functionListing cones (optionListing cones) none)
    (productListing (matrixListing frees (sumListing cones frees))
      (predicateListing (sumListing cones frees).elements (sumListing cones frees).complete))
  let assemble := fun record : (C → Option C) × (F → Sum C F → Prop) × (Sum C F → Prop) =>
    LevelAssemblyData.mk record.1 record.2.1 record.2.2
  exact listingFromCover (records.elements.map assemble) (fun data =>
    List.mem_map.mpr ⟨(data.focus, data.freeEdges, data.direct),
      records.complete _, by cases data; rfl⟩)
end
section
variable {C : Type u} {F : Type w}
noncomputable def levelAssemblyListing (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) : FiniteListing (LevelAssembly C F allowed ret) :=
  subtypeListing (levelAssemblyDataListing cones frees) (fun data => LevelAssemblySpec data allowed ret)
end
section
variable {C : Type u} {F : Type w}
noncomputable def fixedFocusLevelAssemblyListing (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :
    FiniteListing (FixedFocusLevelAssembly forest allowed ret) :=
  subtypeListing (levelAssemblyListing cones frees allowed ret) (fun assembly => assembly.val.focus = forest.val)
end
section
variable {C : Type u} {F : Type w}
noncomputable def fixedFocusAssemblyPlainTable (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (key : Nat × Nat × Bool) : Int :=
  ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map
    (fixedFocusAssemblyPlainWeight cones frees forest allowed ret key)).sum
end
section

def layerProductionSourceAllowed {cones frees : Nat} (input : LayerProductionSourceInput cones frees) : Fin cones → Bool :=
  layerProductionReadWord cones input.allowedWord input.allowedWidth
end
section

def layerProductionSourceForest {cones frees : Nat} (input : LayerProductionSourceInput cones frees) :
    RootedFocusForest (Fin cones) :=
  ⟨layerProductionReadWord cones input.focusWord input.focusWidth, input.acyclic⟩
end
section
variable {C : Type u} {F : Type}
def layerProductionFocusUpMask [DecidableEq C] (focus : C → Option C) (vertex : C) : Bool :=
  decide (focus vertex = none)
end
section
variable {C : Type u} {F : Type}
def layerPlainProductionFixedFocusQuery [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (allowed : C → Bool) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) : Int :=
  layerPlainProductionMaskedRootQuery cones focus allowed (layerProductionFocusUpMask focus) physical returnPresent key
end
section

def layerProductionSourcePhysical {cones frees : Nat} (input : LayerProductionSourceInput cones frees) : Nat :=
  frees - bitValue input.returnLabel.isSome
end
section

def layerProductionSourcePlainQuery {cones frees : Nat} (input : LayerProductionSourceInput cones frees)
    (key : Nat × Nat × Bool) : Int :=
  layerPlainProductionFixedFocusQuery (finListing cones) (layerProductionSourceForest input).val
    (layerProductionSourceAllowed input) (layerProductionSourcePhysical input) input.returnLabel.isSome key
end
section

theorem layer_production_source_plain_query {cones frees : Nat} (input : LayerProductionSourceInput cones frees) (key : Nat × Nat × Bool) : layerProductionSourcePlainQuery input
    key = fixedFocusAssemblyPlainTable (finListing cones) (finListing frees) (layerProductionSourceForest input) (fun vertex => layerProductionSourceAllowed input vertex = true)
    input.returnLabel key := by sorry
end
section
variable {C : Type u} {F : Type w}
abbrev LevelFreeEscapeBits (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) :=
  {escape : F → Bool // LevelFreeEscapeRule cones frees data ret escape}
end
section
variable {C : Type u} {F : Type w} {V : Type q}
noncomputable def levelAssemblyFullHistogram (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F)
    (escape : LevelFreeEscapeBits cones frees data ret) : (Nat × Bool) → Nat :=
  fun tag => selectionSize frees.elements
    (fun f => levelFreeRefinedKey cones frees data escape.val ret f = tag)
end
section
variable {C : Type u} {F : Type w}
noncomputable def levelFreeEscapeBitsListing (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : FiniteListing (LevelFreeEscapeBits cones frees data ret) :=
  subtypeListing (functionListing frees boolListing false) (LevelFreeEscapeRule cones frees data ret)
end
section
variable {C : Type u} {F : Type w} {V : Type q}
noncomputable def levelAssemblyFullRefinedWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (histogram : (Nat × Bool) → Nat) : Int :=
  ((levelFreeEscapeBitsListing cones frees data ret).elements.map (fun escape =>
    if levelAssemblyFullHistogram cones frees data ret escape = histogram then (1 : Int) else 0)).sum
end
section
variable {C : Type u} {F : Type w}
noncomputable def fixedFocusAssemblyFullRefinedWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat)
    (assembly : FixedFocusLevelAssembly forest allowed ret) : Int :=
  if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
    levelAssemblyFullRefinedWeight cones frees assembly.val.val ret histogram else 0
end
section
variable {C : Type u} {F : Type w}
noncomputable def fixedFocusAssemblyFullRefinedTable (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int :=
  ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map
    (fixedFocusAssemblyFullRefinedWeight cones frees forest allowed ret key histogram)).sum
end
section
variable {C : Type u} {F : Type}
def layerRefinedProductionHistogramEqual (first second : LayerRefinedProductionClasses) : Bool :=
  (first ++ second).all (fun entry =>
    decide (layerRefinedProductionClassHistogram first entry.fst =
      layerRefinedProductionClassHistogram second entry.fst))
end
section
variable {C : Type u} {F : Type}
def layerRefinedProductionEncodedOutputTest (key : Nat × Nat × Bool)
    (histogram : LayerRefinedProductionClasses) (output : LayerRefinedProductionOutputKey) : Int :=
  if output.fst = key then
    if layerRefinedProductionHistogramEqual output.snd histogram = true then 1 else 0
  else 0
end
section
variable {C : Type u}
def layerRefinedProductionRootCache (C : Type u) (physical : Nat) (returnPresent : Bool) :
    LayerRefinedProductionCacheData C where
  previousCones := fun _ => false
  olderCones := fun _ => false
  previousPhysical := 0
  olderPhysical := []
  unplacedPhysical := physical
  returnStatus := if returnPresent then 1 else 0
end
section
variable {C : Type u}
theorem layer_refined_production_raw_root_valid (cones : FiniteListing C) (focus : C → Option C) (physical : Nat) (returnPresent : Bool) : LayerRefinedProductionCacheValid cones
    focus (layerRefinedProductionCacheRemaining cones (layerRefinedProductionRootCache C physical returnPresent)) (layerRefinedProductionRootCache C physical returnPresent) := by
    sorry
end
section
variable {C : Type u}
def layerRefinedProductionPrunedMemoRootTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (physical : Nat) (returnPresent : Bool) :
    FiniteWeightedTable LayerRefinedProductionOutputKey :=
  (layerRefinedProductionPrunedMemoEvaluate cones focus
    (layerRefinedProductionCacheRemaining cones (layerRefinedProductionRootCache C physical returnPresent))
    (layerRefinedProductionRootCache C physical returnPresent)
    (layer_refined_production_raw_root_valid cones focus physical returnPresent) []).fst
end
section
variable {C : Type u} {F : Type}
def layerRefinedProductionPrunedMemoRootQuery [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  weightedTableObservation (layerRefinedProductionPrunedMemoRootTable cones focus physical returnPresent)
    (layerRefinedProductionEncodedOutputTest key histogram)
end
section
variable {C : Type u} {F : Type}
def layerRefinedProductionFixedFocusFullQuery [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (allowed : C → Bool) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  if layerRefinedProductionPortalCheck cones focus allowed = true then
    layerRefinedProductionPrunedMemoRootQuery cones focus physical returnPresent key histogram
  else 0
end
section

def layerProductionSourceFullRefinedQuery {cones frees : Nat} (input : LayerProductionSourceInput cones frees)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  layerRefinedProductionFixedFocusFullQuery (finListing cones) (layerProductionSourceForest input).val
    (layerProductionSourceAllowed input) (layerProductionSourcePhysical input) input.returnLabel.isSome key histogram
end
section

theorem layer_production_source_full_refined_query {cones frees : Nat} (input : LayerProductionSourceInput cones frees) (key : Nat × Nat × Bool) (histogram :
    LayerRefinedProductionClasses) : layerProductionSourceFullRefinedQuery input key histogram = fixedFocusAssemblyFullRefinedTable (finListing cones) (finListing frees)
    (layerProductionSourceForest input) (fun vertex => layerProductionSourceAllowed input vertex = true) input.returnLabel key (layerRefinedProductionClassHistogram histogram) :=
    by sorry
end
section
variable {C : Type u} {F : Type w} {V : Type q}
noncomputable def levelAssemblyPhysicalHistogram (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F)
    (escape : LevelFreeEscapeBits cones frees data ret) : (Nat × Bool) → Nat :=
  fun tag => selectionSize frees.elements
    (fun f => ret ≠ some f ∧ levelFreeRefinedKey cones frees data escape.val ret f = tag)
end
section
variable {C : Type u} {F : Type w} {V : Type q}
noncomputable def levelAssemblyPhysicalRefinedWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (histogram : (Nat × Bool) → Nat) : Int :=
  ((levelFreeEscapeBitsListing cones frees data ret).elements.map (fun escape =>
    if levelAssemblyPhysicalHistogram cones frees data ret escape = histogram then (1 : Int) else 0)).sum
end
section
variable {C : Type u} {F : Type w}
noncomputable def fixedFocusAssemblyPhysicalRefinedTable (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int :=
  ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map (fun assembly =>
    if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
      levelAssemblyPhysicalRefinedWeight cones frees assembly.val.val ret histogram else 0)).sum
end
section
variable {C : Type u} {F : Type}
def layerRefinedProductionPrunedMemoRootPhysicalQuery [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  layerRefinedProductionPrunedMemoRootQuery cones focus physical returnPresent key
    (layerRefinedProductionFullTerminalClasses (layerRefinedProductionRootCache C physical returnPresent) histogram)
end
section
variable {C : Type u} {F : Type}
def layerRefinedProductionMaskedRootQuery [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (allowed up : C → Bool)
    (physical : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool)
    (histogram : LayerRefinedProductionClasses) : Int :=
  if layerRefinedProductionPortalCheck cones focus allowed = true then
    if layerRefinedProductionExitCheck cones focus up = true then
      layerRefinedProductionPrunedMemoRootPhysicalQuery cones focus physical returnPresent key histogram
    else 0
  else 0
end
section
variable {C : Type u} {F : Type}
def layerRefinedProductionFixedFocusPhysicalQuery [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (allowed : C → Bool) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  layerRefinedProductionMaskedRootQuery cones focus allowed (layerProductionFocusUpMask focus)
    physical returnPresent key histogram
end
section

def layerProductionSourcePhysicalRefinedQuery {cones frees : Nat} (input : LayerProductionSourceInput cones frees)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  layerRefinedProductionFixedFocusPhysicalQuery (finListing cones) (layerProductionSourceForest input).val
    (layerProductionSourceAllowed input) (layerProductionSourcePhysical input) input.returnLabel.isSome key histogram
end
section

theorem layer_production_source_physical_refined_query {cones frees : Nat} (input : LayerProductionSourceInput cones frees) (key : Nat × Nat × Bool) (histogram :
    LayerRefinedProductionClasses) : layerProductionSourcePhysicalRefinedQuery input key histogram = fixedFocusAssemblyPhysicalRefinedTable (finListing cones) (finListing frees)
    (layerProductionSourceForest input) (fun vertex => layerProductionSourceAllowed input vertex = true) input.returnLabel key (layerRefinedProductionClassHistogram histogram) :=
    by sorry
end
section

structure LayerProductionRawSourceInput (cones frees : Nat) where
  focusWord : List (Option (Fin cones))
  allowedWord : List Bool
  returnLabel : Option (Fin frees)
  focusWidth : focusWord.length = cones
  allowedWidth : allowedWord.length = cones
end
section

def layerProductionRawSourceAllowed {cones frees : Nat} (input : LayerProductionRawSourceInput cones frees) : Fin cones → Bool :=
  layerProductionReadWord cones input.allowedWord input.allowedWidth
end
section

def layerProductionRawSourceFocus {cones frees : Nat} (input : LayerProductionRawSourceInput cones frees) :
    Fin cones → Option (Fin cones) :=
  layerProductionReadWord cones input.focusWord input.focusWidth
end
section

def layerProductionRawSourceFullRefinedQuery {cones frees : Nat} (input : LayerProductionRawSourceInput cones frees)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  layerRefinedProductionFixedFocusFullQuery (finListing cones) (layerProductionRawSourceFocus input)
    (layerProductionRawSourceAllowed input) (frees - bitValue input.returnLabel.isSome) input.returnLabel.isSome key histogram
end
section

def layerProductionRawSourceOfFunctions (cones frees : Nat) (focus : Fin cones → Option (Fin cones))
    (allowed : Fin cones → Bool) (ret : Option (Fin frees)) : LayerProductionRawSourceInput cones frees :=
  ⟨List.ofFn focus, List.ofFn allowed, ret, List.length_ofFn, List.length_ofFn⟩
end
section
variable {C : Type u} {F : Type v}
abbrev RawFocusLevelAssembly (focus : C → Option C) (allowed : C → Prop) (ret : Option F) :=
  {assembly : LevelAssembly C F allowed ret // assembly.val.focus = focus}
end
section
variable {C : Type u} {F : Type v}
noncomputable def rawFocusLevelAssemblyListing (cones : FiniteListing C) (frees : FiniteListing F)
    (focus : C → Option C) (allowed : C → Prop) (ret : Option F) :
    FiniteListing (RawFocusLevelAssembly focus allowed ret) :=
  subtypeListing (levelAssemblyListing cones frees allowed ret) (fun assembly => assembly.val.focus = focus)
end
section
variable {C : Type u} {F : Type v}
noncomputable def rawFocusAssemblyFullRefinedTable (cones : FiniteListing C) (frees : FiniteListing F)
    (focus : C → Option C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int := by
  classical
  exact ((rawFocusLevelAssemblyListing cones frees focus allowed ret).elements.map (fun assembly =>
    if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
      levelAssemblyFullRefinedWeight cones frees assembly.val.val ret histogram else 0)).sum
end
section

theorem layer_production_raw_source_full_refined_functions (cones frees : Nat) (focus : Fin cones → Option (Fin cones)) (allowed : Fin cones → Bool) (ret : Option (Fin frees)) (key
    : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : layerProductionRawSourceFullRefinedQuery (layerProductionRawSourceOfFunctions cones frees focus allowed ret)
    key histogram = rawFocusAssemblyFullRefinedTable (finListing cones) (finListing frees) focus (fun vertex => allowed vertex = true) ret key (layerRefinedProductionClassHistogram
    histogram) := by sorry
end
section

def layerProductionRawSourcePhysicalRefinedQuery {cones frees : Nat} (input : LayerProductionRawSourceInput cones frees)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  layerRefinedProductionFixedFocusPhysicalQuery (finListing cones) (layerProductionRawSourceFocus input)
    (layerProductionRawSourceAllowed input) (frees - bitValue input.returnLabel.isSome) input.returnLabel.isSome key histogram
end
section
variable {C : Type u} {F : Type v}
noncomputable def rawFocusAssemblyPhysicalRefinedTable (cones : FiniteListing C) (frees : FiniteListing F)
    (focus : C → Option C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int := by
  classical
  exact ((rawFocusLevelAssemblyListing cones frees focus allowed ret).elements.map (fun assembly =>
    if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
      levelAssemblyPhysicalRefinedWeight cones frees assembly.val.val ret histogram else 0)).sum
end
section

theorem layer_production_raw_source_physical_refined_functions (cones frees : Nat) (focus : Fin cones → Option (Fin cones)) (allowed : Fin cones → Bool) (ret : Option (Fin frees))
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : layerProductionRawSourcePhysicalRefinedQuery (layerProductionRawSourceOfFunctions cones frees focus
    allowed ret) key histogram = rawFocusAssemblyPhysicalRefinedTable (finListing cones) (finListing frees) focus (fun vertex => allowed vertex = true) ret key
    (layerRefinedProductionClassHistogram histogram) := by sorry
end
section

abbrev LayerProductionSourceMask (size : Nat) := {word : List Bool // word.length = size}
end
section

abbrev LayerProductionSourceRawRecord (size : Nat) (cache : LayerPlainProductionCacheData (Fin size)) :=
  (LayerProductionSourceMask size × Bool) × Fin (cache.unplacedPhysical + 1)
end
section

theorem layer_production_ofFn_read_word {A : Type u} (size : Nat) (word : List A) (width : word.length = size) : List.ofFn (layerProductionReadWord size word width) = word := by
    sorry
end
section

theorem layer_production_read_word_ofFn {A : Type u} (size : Nat) (values : Fin size → A) : layerProductionReadWord size (List.ofFn values) List.length_ofFn = values := by sorry
end
section

def layerProductionSourceMaskLabels (size : Nat) : LabelIso (LayerProductionSourceMask size) (Fin size → Bool) where
  forward word := layerProductionReadWord size word.val word.property
  backward mask := ⟨List.ofFn mask, List.length_ofFn⟩
  left_inverse word := Subtype.ext (layer_production_ofFn_read_word size word.val word.property)
  right_inverse mask := layer_production_read_word_ofFn size mask
end
section

def layerProductionSourceRawRecordLabels (size : Nat) (cache : LayerPlainProductionCacheData (Fin size)) :
    LabelIso (LayerProductionSourceRawRecord size cache) (LayerPlainProductionRawRecord cache) where
  forward record := (((layerProductionSourceMaskLabels size).forward record.fst.fst, record.fst.snd), record.snd)
  backward record := (((layerProductionSourceMaskLabels size).backward record.fst.fst, record.fst.snd), record.snd)
  left_inverse record := by
    rcases record with ⟨⟨word, picked⟩, fresh⟩
    exact congrArg (fun mask => ((mask, picked), fresh)) ((layerProductionSourceMaskLabels size).left_inverse word)
  right_inverse record := by
    rcases record with ⟨⟨mask, picked⟩, fresh⟩
    exact congrArg (fun mask => ((mask, picked), fresh)) ((layerProductionSourceMaskLabels size).right_inverse mask)
end
section

def layerProductionSourceRecordCheck (size : Nat) (focus : Fin size → Option (Fin size))
    (cache : LayerPlainProductionCacheData (Fin size)) (record : LayerProductionSourceRawRecord size cache) : Bool :=
  layerPlainProductionRecordCheck (finListing size) focus cache
    ((layerProductionSourceRawRecordLabels size cache).forward record)
end
section

abbrev LayerProductionSourceRecord (size : Nat) (focus : Fin size → Option (Fin size))
    (cache : LayerPlainProductionCacheData (Fin size)) :=
  {record : LayerProductionSourceRawRecord size cache // layerProductionSourceRecordCheck size focus cache record = true}
end
section

def layerProductionSourceRecordLabels (size : Nat) (focus : Fin size → Option (Fin size))
    (cache : LayerPlainProductionCacheData (Fin size)) :
    LabelIso (LayerProductionSourceRecord size focus cache) (LayerPlainProductionRecord (finListing size) focus cache) :=
  markedSubtypeLabels (layerProductionSourceRawRecordLabels size cache)
    (fun record => layerProductionSourceRecordCheck size focus cache record = true)
    (fun record => layerPlainProductionRecordCheck (finListing size) focus cache record = true)
    (fun _ => Iff.rfl)
end
section

def layerProductionBooleanWords : Nat → List (List Bool)
  | 0 => [[]]
  | size + 1 => boolListing.elements.flatMap (fun head =>
      (layerProductionBooleanWords size).map (List.cons head))
end
section

theorem layer_production_boolean_words_mem (size : Nat) (word : List Bool) : word ∈ layerProductionBooleanWords size ↔ word.length = size := by sorry
end
section

theorem layer_production_boolean_words_nodup (size : Nat) : (layerProductionBooleanWords size).Nodup := by sorry
end
section

def layerProductionSourceMaskListing (size : Nat) : FiniteListing (LayerProductionSourceMask size) where
  elements := (layerProductionBooleanWords size).attach.map
    (fun word => ⟨word.val, (layer_production_boolean_words_mem size word.val).mp word.property⟩)
  nodup := by
    have projected : (((layerProductionBooleanWords size).attach.map
        (fun word => (⟨word.val, (layer_production_boolean_words_mem size word.val).mp word.property⟩ :
          LayerProductionSourceMask size))).map Subtype.val).Nodup := by
      simp only [List.map_map, Function.comp_def]
      change ((layerProductionBooleanWords size).attach.map Subtype.val).Nodup
      rw [List.attach_map_subtype_val]
      exact layer_production_boolean_words_nodup size
    exact List.Pairwise.of_map Subtype.val (fun a b different same => different (congrArg Subtype.val same)) projected
  complete word := List.mem_map.mpr
    ⟨⟨word.val, (layer_production_boolean_words_mem size word.val).mpr word.property⟩, List.mem_attach _ _, rfl⟩
end
section

def layerProductionSourceRawRecordListing (size : Nat) (cache : LayerPlainProductionCacheData (Fin size)) :
    FiniteListing (LayerProductionSourceRawRecord size cache) :=
  productListing (productListing (layerProductionSourceMaskListing size) boolListing)
    (finListing (cache.unplacedPhysical + 1))
end
section

def layerProductionSourceRecordListing (size : Nat) (focus : Fin size → Option (Fin size))
    (cache : LayerPlainProductionCacheData (Fin size)) : FiniteListing (LayerProductionSourceRecord size focus cache) :=
  nativeTagFiberListing (layerProductionSourceRawRecordListing size cache)
    (layerProductionSourceRecordCheck size focus cache) true
end
section

theorem layer_production_source_record_binomial_sum (size : Nat) (focus : Fin size → Option (Fin size)) (cache : LayerPlainProductionCacheData (Fin size)) (weight :
    LayerPlainProductionRecord (finListing size) focus cache → Int) : ((layerProductionSourceRecordListing size focus cache).elements.map (fun record => (Binomial
    cache.unplacedPhysical record.val.snd.val : Int) * weight ((layerProductionSourceRecordLabels size focus cache).forward record))).sum = ((layerPlainProductionRecordListing
    (finListing size) focus cache).elements.map (fun record => (Binomial cache.unplacedPhysical record.val.snd.val : Int) * weight record)).sum := by sorry
end
section
variable {C : Type u}
def layerPlainProductionChildObservation (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (lookup : LayerPlainProductionLookup focus) (key : Nat × Nat × Bool)
    (child : LayerPlainProductionDescendingChild cones focus cache) : Int :=
  layerPlainProductionShiftLookup child.val.snd key (lookup child.val.fst child.property.1)
end
section

def layerProductionSourcePlainChildTable (size : Nat) (focus : Fin size → Option (Fin size))
    (cache : LayerPlainProductionCacheData (Fin size)) (valid : LayerPlainProductionCacheValid focus cache) :
    FiniteWeightedTable (LayerPlainProductionDescendingChild (finListing size) focus cache) :=
  weightedTableBind
    ((layerProductionSourceRecordListing size focus cache).elements.map
      (fun record => (record, (Binomial cache.unplacedPhysical record.val.snd.val : Int))))
    (fun record =>
      let decoded := (layerProductionSourceRecordLabels size focus cache).forward record
      if layerPlainProductionFedRecordCheck (finListing size) focus cache decoded.val = true then
        layerPlainProductionRecordChildTable (finListing size) focus cache valid decoded
      else [])
end
section

theorem layer_production_source_plain_recursive_equation (size : Nat) (focus : Fin size → Option (Fin size)) (acyclic : Acyclic (fun first second => focus first = some second))
    (cache : LayerPlainProductionCacheData (Fin size)) (valid : LayerPlainProductionCacheValid focus cache) (key : Nat × Nat × Bool) : layerPlainProductionRecursiveLookup
    (finListing size) focus cache valid key = layerPlainProductionZeroLookup (finListing size) cache key + weightedTableObservation (layerProductionSourcePlainChildTable size focus
    cache valid) (layerPlainProductionChildObservation (finListing size) focus cache (layerPlainProductionRecursiveLookup (finListing size) focus) key) := by sorry
end
section

def layerProductionSourceRefinedChildTable (size : Nat) (focus : Fin size → Option (Fin size))
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData (Fin size))
    (valid : LayerRefinedProductionCacheValid (finListing size) focus ownerWidth cache) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild (finListing size) focus ownerWidth cache) :=
  let plain := layerRefinedProductionCachePlain cache
  weightedTableBind
    ((layerProductionSourceRecordListing size focus plain).elements.map
      (fun record => (record, (Binomial cache.unplacedPhysical record.val.snd.val : Int))))
    (fun record =>
      let decoded := (layerProductionSourceRecordLabels size focus plain).forward record
      if layerPlainProductionFedRecordCheck (finListing size) focus plain decoded.val = true then
        layerRefinedProductionRecordChildTable (finListing size) focus ownerWidth cache valid decoded
      else [])
end
section
variable {C : Type u}
noncomputable def layerRefinedProductionRecursiveChildObservation [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (parent : LayerRefinedProductionCacheData C) (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat)
    (child : LayerRefinedProductionDescendingChild cones focus ownerWidth parent) : Int :=
  layerPlainProductionShiftLookup child.val.snd key
    (fun leaf => weightedTableObservation
      (layerRefinedProductionRecursiveTable cones focus ownerWidth child.val.fst child.property.1)
      (layerRefinedProductionOutputTest leaf histogram))
end
section

theorem layer_production_source_refined_recursive_equation (size : Nat) (focus : Fin size → Option (Fin size)) (acyclic : Acyclic (fun first second => focus first = some second))
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData (Fin size)) (valid : LayerRefinedProductionCacheValid (finListing size) focus ownerWidth cache) (key : Nat × Nat ×
    Bool) (histogram : (Nat × Bool) → Nat) : weightedTableObservation (layerRefinedProductionRecursiveTable (finListing size) focus ownerWidth cache valid)
    (layerRefinedProductionOutputTest key histogram) = weightedTableObservation (layerRefinedProductionZeroTable (finListing size) cache) (layerRefinedProductionOutputTest key
    histogram) + weightedTableObservation (layerProductionSourceRefinedChildTable size focus ownerWidth cache valid) (layerRefinedProductionRecursiveChildObservation (finListing
    size) focus ownerWidth cache key histogram) := by sorry
end
theorem publication_final_ancestor_children_complete (state : MarkedStrongState.{u}) (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1)) (a : {a // frame.region (d+1) a}) :
    a ∈ (towerAncestorPhysicalChildren state d frame).elements := by sorry
theorem publication_final_ancestor_children_nodup (state : MarkedStrongState.{u}) (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1)) : (towerAncestorPhysicalChildren state
    d frame).elements.Nodup := by sorry
theorem publication_final_ancestor_parent_value (state : MarkedStrongState.{u}) (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1)) (a : {a // frame.region (d+1) a}) :
    @Subtype.val state.carrier (frame.region d) (towerAncestorParentSource state d frame a) = a.val := by sorry
theorem publication_final_ancestor_node_region (state : MarkedStrongState.{u}) (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    (markedTowerOriginalAncestorNode state d frame positive).region = frame.region d := by sorry
theorem publication_final_ancestor_node_entry (state : MarkedStrongState.{u}) (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) : @Subtype.val
    state.carrier (frame.region d) (markedTowerOriginalAncestorNode state d frame positive).entry = frame.header d := by sorry
theorem publication_final_ancestor_numeric_parent (state : MarkedStrongState.{u}) (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    MarkedTowerOriginalAncestorNumericParent state d frame positive = OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d frame positive) := by sorry
theorem publication_final_ancestor_return_child_none (state : MarkedStrongState.{u}) (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1)) : towerAncestorReturnChild state d
    frame none ↔ False := by sorry
theorem publication_final_ancestor_return_child_some (state : MarkedStrongState.{u}) (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1)) (a : {a // frame.region d a}) :
    towerAncestorReturnChild state d frame (some a) ↔ frame.region (d+1) a.val := by sorry
section
variable (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
theorem publication_final_return_state_carrier : (OriginalTowerReturnNode.returnState state node).carrier = Option {v // node.region v} := by sorry
theorem publication_final_return_state_vertices : @Eq (FiniteListing (Option {v // node.region v})) (OriginalTowerReturnNode.returnState state node).vertices (optionListing
    (subtypeListing state.vertices node.region)) := by sorry
theorem publication_final_return_state_relation (a b : Option {v // node.region v}) : (OriginalTowerReturnNode.returnState state node).relation a b ↔ returnRelation state.relation
    node.region node.entry a b := by sorry
theorem publication_final_return_state_header : @Eq (Option {v // node.region v}) (OriginalTowerReturnNode.returnState state node).header (some node.entry) := by sorry
theorem publication_final_return_state_marks_none : (OriginalTowerReturnNode.returnState state node).marks none ↔ False := by sorry
theorem publication_final_return_state_marks_some (a : {v // node.region v}) : (OriginalTowerReturnNode.returnState state node).marks (some a) ↔ state.marks a.val ∧ a.val ≠
    node.entry.val := by sorry
end
section
variable {C : Type u}
variable (frame : MarkedTowerPhysicalLevelFrame C)
variable (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
  {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
variable (children : ∀ q, MarkedTowerPhysicalCellFat frame q →
  MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
theorem publication_final_tree_independent_node (marks : C → Prop) : MarkedTowerPhysicalTreeIndependentCoreCells (.node frame sources children) marks ↔ ((∀ q,q≠frame.root → ∀ S e,
    HierarchyDescent (markedTowerPhysicalTreeInternal frame children) (fun a => frame.owner a=q) (frame.entry q) S e → (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a) ∧ ∀ q
    fat,MarkedTowerPhysicalTreeIndependentCoreCells (children q fat) (markedTowerFiniteNativeChildMarks frame marks q)) := by sorry
theorem publication_final_tree_native_node (marks : C → Prop) (ret : Option C) : MarkedTowerPhysicalTreeNativeLevels (.node frame sources children) marks ret ↔ (LevelMarkedFlatSpec
    frame.outer.val frame.root (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q)) (ret.map frame.owner) ∧ ∀ q
    fat,MarkedTowerPhysicalTreeNativeLevels (children q fat) (markedTowerFiniteNativeChildMarks frame marks q) (some none)) := by sorry
theorem publication_final_tree_pins_node (header : C) (marks : C → Prop) (entries : ∀ q : frame.quotient, frame.owner (frame.entry q)=q) : markedTowerPhysicalTreePins (.node frame
    sources children) header marks ↔ (frame.entry frame.root=header ∧ ∀ q fat,markedTowerPhysicalTreePins (children q fat) (some (⟨frame.entry q,entries q⟩ : SelfcoreTowerCell
    frame.owner q)) (markedTowerFiniteNativeChildMarks frame marks q)) := by sorry
theorem publication_final_tree_body_node (entries : ∀ q : frame.quotient, frame.owner (frame.entry q)=q) : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children) ↔ (∀
    q fat, (Strong (fun a b : SelfcoreTowerCell frame.owner q => markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ∧ Loopless (fun a b : SelfcoreTowerCell
    frame.owner q => markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ∧ T1T2Collapse (fun a b : SelfcoreTowerCell frame.owner q =>
    markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) (⟨frame.entry q,entries q⟩ : SelfcoreTowerCell frame.owner q)) ∧ MarkedTowerPhysicalTreeBodyAdmissible
    (children q fat)) := by sorry
theorem publication_final_tree_returns_node (entries : ∀ q : frame.quotient, frame.owner (frame.entry q)=q) : MarkedTowerPhysicalTreeFaithfulReturns (.node frame sources children)
    ↔ (∀ q fat, markedTowerPhysicalTreeRelation (children q fat) = returnRelation (markedTowerPhysicalTreeRelation (.node frame sources children)) (fun a => frame.owner a=q)
    (⟨frame.entry q,entries q⟩ : SelfcoreTowerCell frame.owner q) ∧ MarkedTowerPhysicalTreeFaithfulReturns (children q fat)) := by sorry
end
theorem publication_final_relation_population {A : Type u} (vertices : List A) (complete : ∀ a, a ∈ vertices) (E : A → A → Prop) : E ∈ (relationListing vertices complete).elements
    := by sorry
theorem publication_final_relation_nodup {A : Type u} (vertices : List A) (complete : ∀ a, a ∈ vertices) : (relationListing vertices complete).elements.Nodup := by sorry
section
variable {V : Type u}
theorem publication_final_actual_return_degree_none (listing : FiniteListing V) (E : V → V → Prop) : levelActualReturnInDegree listing E none = 0 := by sorry
theorem publication_final_actual_return_degree_some (listing : FiniteListing V) (E : V → V → Prop) (r : V) : levelActualReturnInDegree listing E (some r) = graphInDegree listing E
    r := by sorry
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (outer : MarkedTowerPhysicalNativeOuter frame marks none)
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
theorem publication_final_root_scalar_fat (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) : markedTowerFiniteRootCellScalarLift fuel vertices frame marks outer
    children q = standaloneSelfcoreLift (levelActualNonReturnDegree frame.vertices outer.val none q) 0 (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children
    q fat).elements.length := by sorry
theorem publication_final_root_scalar_thin (q : frame.quotient) (thin : ¬ MarkedTowerPhysicalCellFat frame q) : markedTowerFiniteRootCellScalarLift fuel vertices frame marks outer
    children q = 1 := by sorry
theorem publication_final_root_shooters (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) : markedTowerFiniteRootCellShootersListing fuel vertices frame marks
    children q fat = subtypeListing (subtypeListing vertices (fun a => frame.owner a=q)) (fun a => markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel
    vertices frame marks children q fat) (some a) none) := by sorry
theorem publication_final_root_decoded_children (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat =
      markedTowerFinitePhysicalCodesDecode fuel
        (optionListing (subtypeListing vertices (fun a => frame.owner a=q)))
        (@Subtype.val
          (MarkedTowerFinitePhysicalCodes fuel (optionListing (subtypeListing vertices (fun a => frame.owner a=q))))
          (fun code =>
            let physical := markedTowerFinitePhysicalCodesDecode fuel
              (optionListing (subtypeListing vertices (fun a => frame.owner a=q))) code
            MarkedTowerPhysicalTreeNativeLevels physical (markedTowerFiniteNativeChildMarks frame marks q) (some none) ∧
            MarkedTowerPhysicalTreeBodyAdmissible physical ∧ MarkedTowerPhysicalTreeFaithfulReturns physical ∧
            markedTowerPhysicalTreePins physical (some ⟨frame.entry q,frame.entryIn q⟩)
              (markedTowerFiniteNativeChildMarks frame marks q) ∧
            MarkedTowerPhysicalTreeIndependentCoreCells physical (markedTowerFiniteNativeChildMarks frame marks q))
          (children ⟨q,fat⟩)) := by sorry
theorem publication_final_child_marks_none (q : frame.quotient) : markedTowerFiniteNativeChildMarks frame marks q none ↔ False := by sorry
theorem publication_final_child_marks_some (q : frame.quotient) (a : SelfcoreTowerCell frame.owner q) : markedTowerFiniteNativeChildMarks frame marks q (some a) ↔ marks a.val ∧
    a.val ≠ frame.entry q := by sorry
theorem publication_final_native_children_type (entries : ∀ q : frame.quotient, frame.owner (frame.entry q)=q) : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks
    = (∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q}, MarkedTowerFiniteIndependentNativePopulation fuel (optionListing (subtypeListing vertices (fun a =>
    frame.owner a=q.val))) (some (⟨frame.entry q.val,entries q.val⟩ : SelfcoreTowerCell frame.owner q.val)) (markedTowerFiniteNativeChildMarks frame marks q.val) (some none)) := by
    sorry
end
section
variable {C : Type u}
theorem publication_final_physical_codes_zero (vertices : FiniteListing C) : MarkedTowerFinitePhysicalCodes 0 vertices = PEmpty := by sorry
theorem publication_final_physical_codes_succ (fuel : Nat) (vertices : FiniteListing C) :
    MarkedTowerFinitePhysicalCodes (fuel+1) vertices = Sigma (fun level : MarkedTowerFiniteEntryLevel C =>
      let frame := markedTowerFiniteEntryLevelFrame vertices level
      (∀ arc : SelfcoreTowerArc frame.outer.val,
        {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a}) ×
      (∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
        MarkedTowerFinitePhysicalCodes fuel (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))))) := by sorry
theorem publication_final_physical_decode_zero (vertices : FiniteListing C) (code : MarkedTowerFinitePhysicalCodes 0 vertices) : markedTowerFinitePhysicalCodesDecode 0 vertices
    code = PEmpty.elim code := by sorry
theorem publication_final_physical_decode_succ (fuel : Nat) (vertices : FiniteListing C)
    (code : MarkedTowerFinitePhysicalCodes (fuel+1) vertices) :
    markedTowerFinitePhysicalCodesDecode (fuel+1) vertices code =
      (let frame := markedTowerFiniteEntryLevelFrame vertices code.fst
       MarkedTowerPhysicalTreeCode.node frame code.snd.1 (fun q fat => markedTowerFinitePhysicalCodesDecode fuel
         (optionListing (subtypeListing vertices (fun a => frame.owner a=q))) (code.snd.2 ⟨q,fat⟩))) := by sorry
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (outer : MarkedTowerPhysicalNativeOuter frame marks none)
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
theorem publication_final_root_targets_complete (q : frame.quotient) (input : MarkedTowerFiniteRootSourceTargets frame marks outer q) : input ∈
    (markedTowerFiniteRootSourceTargetsListing frame marks outer q).elements := by sorry
theorem publication_final_root_targets_nodup (q : frame.quotient) : (markedTowerFiniteRootSourceTargetsListing frame marks outer q).elements.Nodup := by sorry
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (outer : MarkedTowerPhysicalNativeOuter frame marks none)
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
theorem publication_final_root_cell_sources_complete (q : frame.quotient) (input : MarkedTowerFiniteRootCellSources fuel vertices frame marks outer children q) : input ∈
    (markedTowerFiniteRootCellSourcesListing fuel vertices frame marks outer children q).elements := by sorry
theorem publication_final_root_cell_sources_nodup (q : frame.quotient) : (markedTowerFiniteRootCellSourcesListing fuel vertices frame marks outer children q).elements.Nodup := by
    sorry
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (outer : MarkedTowerPhysicalNativeOuter frame marks none)
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
theorem publication_final_root_cell_product_complete (input : ∀ q : frame.quotient, MarkedTowerFiniteRootCellSources fuel vertices frame marks outer children q) : input ∈
    (markedTowerFiniteRootCoveredCellProductListing fuel vertices frame marks outer children).elements := by sorry
theorem publication_final_root_cell_product_nodup : (markedTowerFiniteRootCoveredCellProductListing fuel vertices frame marks outer children).elements.Nodup := by sorry
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_value_levelFreePlainClass (data : LevelAssemblyData C F) (ret : Option F) (f : F) : levelFreePlainClass data ret f = (
  decide (∃ v, LevelPhysicalNode ret v ∧ data.freeEdges f v)
) := by sorry
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_value_levelPlainTerminalWeight (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : levelPlainTerminalWeight frees data ret = (
  2 ^ selectionSize frees.elements (fun f => levelFreePlainClass data ret f = true)
) := by sorry
end
section
variable {V : Type u} {h : V} {seeds : V → Prop} {ret : Option V}
theorem publication_final_value_levelMarkedFlatGraphListing (listing : FiniteListing V) (h : V) (seeds : V → Prop) (ret : Option V) : levelMarkedFlatGraphListing listing h seeds ret = (
  subtypeListing (relationListing listing.elements listing.complete) (fun E => LevelMarkedFlatSpec E h seeds ret)
) := by sorry
end
section
variable {C : Type u}
theorem publication_final_value_markedTowerFiniteEntryLevelFrame (vertices : FiniteListing C)
    (level : MarkedTowerFiniteEntryLevel C) : markedTowerFiniteEntryLevelFrame vertices level = (
  {
    quotient := MarkedTowerFiniteEntrySlot level.fst
    vertices := subtypeListing vertices (fun a => level.fst.val a=a)
    root := level.snd.fst
    owner a := ⟨level.fst.val a,level.fst.property a⟩
    entry a := a.val
    entryIn a := Subtype.ext a.property
    outer := level.snd.snd.val
    flat := level.snd.snd.property.1
    singletonRoot a same := level.snd.snd.property.2 a (congrArg Subtype.val same)
  }
) := by sorry
end
section
variable {C : Type u}
theorem publication_final_value_MarkedTowerFiniteIndependentNativePopulation (fuel : Nat)
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C) : MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks ret = (
  {code : MarkedTowerFinitePhysicalCodes fuel vertices //
    let physical := markedTowerFinitePhysicalCodesDecode fuel vertices code
    MarkedTowerPhysicalTreeNativeLevels physical marks ret ∧
      MarkedTowerPhysicalTreeBodyAdmissible physical ∧ MarkedTowerPhysicalTreeFaithfulReturns physical ∧
        markedTowerPhysicalTreePins physical header marks ∧ MarkedTowerPhysicalTreeIndependentCoreCells physical marks}
) := by sorry
end
section

theorem publication_final_value_towerPhysicalMinimumExit (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (a : state.carrier) : towerPhysicalMinimumExit state frame a = (
  firstExitLayer depth (towerPhysicalLayerHit state frame a)
) := by sorry
end
section

theorem publication_final_value_layerProductionSourceRawRecordListing (size : Nat) (cache : LayerPlainProductionCacheData (Fin size)) : layerProductionSourceRawRecordListing size cache = (
  productListing (productListing (layerProductionSourceMaskListing size) boolListing)
    (finListing (cache.unplacedPhysical + 1))
) := by sorry
end
section

theorem publication_final_value_layerProductionSourceRecordListing (size : Nat) (focus : Fin size → Option (Fin size))
    (cache : LayerPlainProductionCacheData (Fin size)) : layerProductionSourceRecordListing size focus cache = (
  nativeTagFiberListing (layerProductionSourceRawRecordListing size cache)
    (layerProductionSourceRecordCheck size focus cache) true
) := by sorry
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_value_levelFreeEscapeBitsListing (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : levelFreeEscapeBitsListing cones frees data ret = (
  subtypeListing (functionListing frees boolListing false) (LevelFreeEscapeRule cones frees data ret)
) := by sorry
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_value_levelAssemblyListing (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) : levelAssemblyListing cones frees allowed ret = (
  subtypeListing (levelAssemblyDataListing cones frees) (fun data => LevelAssemblySpec data allowed ret)
) := by sorry
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_value_fixedFocusLevelAssemblyListing (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) : fixedFocusLevelAssemblyListing cones frees forest allowed ret = (
  subtypeListing (levelAssemblyListing cones frees allowed ret) (fun assembly => assembly.val.focus = forest.val)
) := by sorry
end
section
variable {C : Type u} {F : Type v}
theorem publication_final_value_rawFocusLevelAssemblyListing (cones : FiniteListing C) (frees : FiniteListing F)
    (focus : C → Option C) (allowed : C → Prop) (ret : Option F) : rawFocusLevelAssemblyListing cones frees focus allowed ret = (
  subtypeListing (levelAssemblyListing cones frees allowed ret) (fun assembly => assembly.val.focus = focus)
) := by sorry
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_value_fixedFocusAssemblyPlainWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (assembly : FixedFocusLevelAssembly forest allowed ret) : fixedFocusAssemblyPlainWeight cones frees forest allowed ret key assembly = (
  if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
    (levelPlainTerminalWeight frees assembly.val.val ret : Int) else 0
) := by sorry
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_value_fixedFocusAssemblyPlainTable (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (key : Nat × Nat × Bool) : fixedFocusAssemblyPlainTable cones frees forest allowed ret key = (
  ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map
    (fixedFocusAssemblyPlainWeight cones frees forest allowed ret key)).sum
) := by sorry
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_value_fixedFocusAssemblyFullRefinedWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat)
    (assembly : FixedFocusLevelAssembly forest allowed ret) : fixedFocusAssemblyFullRefinedWeight cones frees forest allowed ret key histogram assembly = (
  if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
    levelAssemblyFullRefinedWeight cones frees assembly.val.val ret histogram else 0
) := by sorry
end
section
variable {C : Type u} {F : Type w} {V : Type q}
theorem publication_final_value_levelAssemblyFullHistogram (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F)
    (escape : LevelFreeEscapeBits cones frees data ret) : levelAssemblyFullHistogram cones frees data ret escape = (
  fun tag => selectionSize frees.elements
    (fun f => levelFreeRefinedKey cones frees data escape.val ret f = tag)
) := by sorry
end
section
variable {C : Type u} {F : Type w} {V : Type q}
theorem publication_final_value_levelAssemblyPhysicalHistogram (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F)
    (escape : LevelFreeEscapeBits cones frees data ret) : levelAssemblyPhysicalHistogram cones frees data ret escape = (
  fun tag => selectionSize frees.elements
    (fun f => ret ≠ some f ∧ levelFreeRefinedKey cones frees data escape.val ret f = tag)
) := by sorry
end
section
variable {C : Type u} {F : Type w} {V : Type q}
theorem publication_final_value_levelAssemblyFullRefinedWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (histogram : (Nat × Bool) → Nat) : levelAssemblyFullRefinedWeight cones frees data ret histogram = (
  ((levelFreeEscapeBitsListing cones frees data ret).elements.map (fun escape =>
    if levelAssemblyFullHistogram cones frees data ret escape = histogram then (1 : Int) else 0)).sum
) := by sorry
end
section
variable {C : Type u} {F : Type w} {V : Type q}
theorem publication_final_value_levelAssemblyPhysicalRefinedWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (histogram : (Nat × Bool) → Nat) : levelAssemblyPhysicalRefinedWeight cones frees data ret histogram = (
  ((levelFreeEscapeBitsListing cones frees data ret).elements.map (fun escape =>
    if levelAssemblyPhysicalHistogram cones frees data ret escape = histogram then (1 : Int) else 0)).sum
) := by sorry
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_value_fixedFocusAssemblyFullRefinedTable (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : fixedFocusAssemblyFullRefinedTable cones frees forest allowed ret key histogram = (
  ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map
    (fixedFocusAssemblyFullRefinedWeight cones frees forest allowed ret key histogram)).sum
) := by sorry
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_value_fixedFocusAssemblyPhysicalRefinedTable (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : fixedFocusAssemblyPhysicalRefinedTable cones frees forest allowed ret key histogram = (
  ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map (fun assembly =>
    if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
      levelAssemblyPhysicalRefinedWeight cones frees assembly.val.val ret histogram else 0)).sum
) := by sorry
end
section
variable {C : Type u} {F : Type v}
theorem publication_final_value_rawFocusAssemblyFullRefinedTable (cones : FiniteListing C) (frees : FiniteListing F)
    (focus : C → Option C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : rawFocusAssemblyFullRefinedTable cones frees focus allowed ret key histogram = (
  by
   classical
   exact ((rawFocusLevelAssemblyListing cones frees focus allowed ret).elements.map (fun assembly =>
     if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
       levelAssemblyFullRefinedWeight cones frees assembly.val.val ret histogram else 0)).sum
) := by sorry
end
section
variable {C : Type u} {F : Type v}
theorem publication_final_value_rawFocusAssemblyPhysicalRefinedTable (cones : FiniteListing C) (frees : FiniteListing F)
    (focus : C → Option C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : rawFocusAssemblyPhysicalRefinedTable cones frees focus allowed ret key histogram = (
  by
   classical
   exact ((rawFocusLevelAssemblyListing cones frees focus allowed ret).elements.map (fun assembly =>
     if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
       levelAssemblyPhysicalRefinedWeight cones frees assembly.val.val ret histogram else 0)).sum
) := by sorry
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_plain_key_none (cones : FiniteListing C) (frees : FiniteListing F) (data : LevelAssemblyData C F) : levelAssemblyPlainKey cones frees data (none : Option
    F) = (selectionSize (sumListing cones frees).elements data.direct, 0, false) := by sorry
theorem publication_final_plain_key_some (cones : FiniteListing C) (frees : FiniteListing F) (data : LevelAssemblyData C F) (r : F) : levelAssemblyPlainKey cones frees data (some
    r) = (selectionSize (sumListing cones frees).elements data.direct, selectionSize frees.elements (fun f => data.freeEdges f (.inr r)), decide (data.direct (.inr r))) := by sorry
theorem publication_final_return_shot_none (data : LevelAssemblyData C F) (f : F) : levelReturnShot data none f = false := by sorry
theorem publication_final_return_shot_some (data : LevelAssemblyData C F) (r f : F) : levelReturnShot data (some r) f = decide (data.freeEdges f (.inr r)) := by sorry
end
theorem publication_final_full_child_feasible {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) (tag : LevelBoundedDegreeShot parentSize) (feasible : bitValue
    tag.2 ≤ tag.1.val) (bound : tag.1.val - bitValue tag.2 < parentSize+1) : levelFiniteFullChildHistogram key tag = (key.2.1 (⟨tag.1.val - bitValue tag.2, bound⟩, tag.2)).val :=
    by sorry
theorem publication_final_full_child_infeasible {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) (tag : LevelBoundedDegreeShot parentSize) (impossible : ¬
    bitValue tag.2 ≤ tag.1.val) : levelFiniteFullChildHistogram key tag = 0 := by sorry
theorem publication_final_return_coordinate_first {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) : (levelFiniteFullReturnCoordinateKey key).1 = key.1 := by
    sorry
theorem publication_final_return_coordinate_histogram {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) (tag : LevelBoundedDegreeShot parentSize) :
    ((levelFiniteFullReturnCoordinateKey key).2.1 tag).val = levelFiniteFullChildHistogram key tag := by sorry
theorem publication_final_return_coordinate_last {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) : (levelFiniteFullReturnCoordinateKey key).2.2 = key.2.2 := by
    sorry
theorem publication_final_root_choice_mark (m x z : Nat) : levelSlotRootChoiceCount .mark m x z = m := by sorry
theorem publication_final_root_choice_child (m x z : Nat) : levelSlotRootChoiceCount .child m x z = x := by sorry
theorem publication_final_root_choice_filler (m x z : Nat) : levelSlotRootChoiceCount .filler m x z = z := by sorry
theorem publication_final_slot_coordinates_forward (k : Nat) (cell : LevelBoundedSlotSignatureCoordinates k) : ((levelBoundedSlotSignatureCoordinatesLabels k).forward cell).val =
    ⟨cell.1.val, cell.2.1.val, cell.2.2.1.val, cell.2.2.2.1, cell.2.2.2.2⟩ := by sorry
theorem publication_final_slot_coordinates_backward (k : Nat) (signature : LevelBoundedSlotSignature k) : (((levelBoundedSlotSignatureCoordinatesLabels k).backward
    signature).1.val, ((levelBoundedSlotSignatureCoordinatesLabels k).backward signature).2.1.val, ((levelBoundedSlotSignatureCoordinatesLabels k).backward signature).2.2.1.val,
    ((levelBoundedSlotSignatureCoordinatesLabels k).backward signature).2.2.2.1, ((levelBoundedSlotSignatureCoordinatesLabels k).backward signature).2.2.2.2) = (signature.val.size,
    signature.val.markCount, signature.val.childCount, signature.val.absorbed, signature.val.rootColor) := by sorry
theorem publication_final_slot_signature_elements (k : Nat) : (levelBoundedSlotSignatureExecutableListing k).elements = (levelBoundedSlotSignatureCoordinatesListing k).elements.map
    (levelBoundedSlotSignatureCoordinatesLabels k).forward := by sorry
theorem publication_final_slot_color_elements : levelSlotRootColorListing.elements = [.mark,.child,.filler] := by sorry
theorem publication_final_source_read_at {A : Type u} (size : Nat) (word : List A) (width : word.length = size) (index : Fin size) (bound : index.val < word.length) :
    layerProductionReadWord size word width index = word[index.val]'bound := by sorry
theorem publication_final_source_mask_forward (size : Nat) (word : LayerProductionSourceMask size) : (layerProductionSourceMaskLabels size).forward word = layerProductionReadWord
    size word.val word.property := by sorry
theorem publication_final_source_mask_backward (size : Nat) (mask : Fin size → Bool) : ((layerProductionSourceMaskLabels size).backward mask).val = List.ofFn mask := by sorry
theorem publication_final_source_raw_forward (size : Nat) (cache : LayerPlainProductionCacheData (Fin size)) (record : LayerProductionSourceRawRecord size cache) :
    (layerProductionSourceRawRecordLabels size cache).forward record = (((layerProductionSourceMaskLabels size).forward record.fst.fst, record.fst.snd), record.snd) := by sorry
theorem publication_final_source_raw_backward (size : Nat) (cache : LayerPlainProductionCacheData (Fin size)) (record : LayerPlainProductionRawRecord cache) :
    (layerProductionSourceRawRecordLabels size cache).backward record = (((layerProductionSourceMaskLabels size).backward record.fst.fst, record.fst.snd), record.snd) := by sorry
theorem publication_final_source_record_forward (size : Nat) (focus : Fin size → Option (Fin size)) (cache : LayerPlainProductionCacheData (Fin size)) (record :
    LayerProductionSourceRecord size focus cache) : ((layerProductionSourceRecordLabels size focus cache).forward record).val = (layerProductionSourceRawRecordLabels size
    cache).forward record.val := by sorry
theorem publication_final_source_record_backward (size : Nat) (focus : Fin size → Option (Fin size)) (cache : LayerPlainProductionCacheData (Fin size)) (record :
    LayerPlainProductionRecord (finListing size) focus cache) : ((layerProductionSourceRecordLabels size focus cache).backward record).val = (layerProductionSourceRawRecordLabels
    size cache).backward record.val := by sorry
theorem publication_final_source_mask_elements (size : Nat) : (layerProductionSourceMaskListing size).elements.map Subtype.val = layerProductionBooleanWords size := by sorry
section
variable {A B : Type}
theorem publication_final_effective_function_elements (domain : ElectionMSOEffectiveFinite A) (codomain : ElectionMSOEffectiveFinite B) (defaultValue : B) :
    (electionMSOEffectiveFunction domain codomain defaultValue).listing.elements = @piCandidates A (fun _ => B) domain.equality (fun _ => codomain.listing.elements) (fun _ =>
    defaultValue) domain.listing.elements := by sorry
theorem publication_final_effective_function_equality (domain : ElectionMSOEffectiveFinite A) (codomain : ElectionMSOEffectiveFinite B) (defaultValue : B) :
    (electionMSOEffectiveFunction domain codomain defaultValue).equality = electionMSOEffectiveFunctionEquality domain.listing codomain.equality := by sorry
theorem publication_final_function_equality_unique (domain : FiniteListing A) (equality : DecidableEq B) (other : DecidableEq (A → B)) : electionMSOEffectiveFunctionEquality domain
    equality = other := by sorry
end
section
variable {A : Type u} {B : A → Type w}
theorem publication_final_pi_set_at [DecidableEq A] (g : ∀ a, B a) (a : A) (b : B a) : piSet g a b a = b := by sorry
theorem publication_final_pi_set_other [DecidableEq A] (g : ∀ a, B a) (a : A) (b : B a) (x : A) (different : x ≠ a) : piSet g a b x = g x := by sorry
theorem publication_final_pi_listing_elements (domain : FiniteListing A) (fibers : ∀ a, FiniteListing (B a)) (defaultValue : ∀ a, B a) : (piListing domain fibers
    defaultValue).elements = piCandidates (fun a => (fibers a).elements) defaultValue domain.elements := by sorry

theorem publication_final_computable_pi_listing_elements [DecidableEq A] (domain : FiniteListing A) (fibers : ∀ a, FiniteListing (B a)) (fallback : ∀ a, B a) : (computablePiListing
    domain fibers fallback).elements = piCandidates (fun a => (fibers a).elements) fallback domain.elements := by sorry
end
theorem publication_final_mso_boolean_elements : electionMSOBoolListing.elements = [false,true] := by sorry
section
variable {I : Type u}
theorem publication_final_composition_vector_value [DecidableEq I] (total : Nat) (classes : FiniteListing I) (row : NumericCompositionRow total classes) (i : I) (bound :
    classes.elements.idxOf i < row.val.length) : (numericCompositionVector total classes row i).val = row.val[classes.elements.idxOf i]'bound := by sorry
theorem publication_final_composition_population_value [DecidableEq I] (total : Nat) (classes : FiniteListing I) (row : NumericCompositionRow total classes) :
    (numericCompositionPopulation total classes row).val = numericCompositionVector total classes row := by sorry
end
theorem publication_final_product_elements {A : Type u} {B : Type w} (first : FiniteListing A) (second : FiniteListing B) : (productListing first second).elements = listProduct
    first.elements second.elements := by sorry
theorem publication_final_boolean_elements : boolListing.elements = [false,true] := by sorry
section
variable {V : Type u} {W : Type v} {I : Type w}
theorem publication_final_native_listing_forward [DecidableEq V] (vertices : FiniteListing V) (vertex : V) : ((nativeListingLabels vertices).forward vertex).val =
    vertices.elements.idxOf vertex := by sorry
theorem publication_final_native_listing_backward [DecidableEq V] (vertices : FiniteListing V) (index : Fin vertices.elements.length) (bound : index.val < vertices.elements.length)
    : (nativeListingLabels vertices).backward index = vertices.elements[index.val]'bound := by sorry
theorem publication_final_native_equal_size_value [DecidableEq V] [DecidableEq W] (source : FiniteListing V) (target : FiniteListing W) (same :
    source.elements.length=target.elements.length) : nativeEqualSizeLabels source target same = (nativeListingLabels source).trans ((finLabelIso same).trans (nativeListingLabels
    target).symm) := by sorry
theorem publication_final_native_tag_fiber_values [DecidableEq I] (vertices : FiniteListing V) (tag : V → I) (color : I) : (nativeTagFiberListing vertices tag color).elements.map
    Subtype.val = vertices.elements.filter (fun vertex => decide (tag vertex=color)) := by sorry
end
section
variable {I : Type u} {C : Type w}
theorem publication_final_tag_coordinates_color (tag : I → C) (vertex : I) : ((tagFiberCoordinates tag).forward vertex).fst = tag vertex := by sorry
theorem publication_final_tag_coordinates_vertex (tag : I → C) (vertex : I) : ((tagFiberCoordinates tag).forward vertex).snd.val = vertex := by sorry
theorem publication_final_tag_coordinates_backward (tag : I → C) (point : Sigma (TagFiber tag)) : (tagFiberCoordinates tag).backward point = point.snd.val := by sorry
end
section
variable {C : Type w} {A : C → Type u} {B : C → Type z}
theorem publication_final_fiberwise_forward (labels : ∀ c, LabelIso (A c) (B c)) (point : Sigma A) : (fiberwiseLabelIso labels).forward point = ⟨point.fst,(labels
    point.fst).forward point.snd⟩ := by sorry
theorem publication_final_fiberwise_backward (labels : ∀ c, LabelIso (A c) (B c)) (point : Sigma B) : (fiberwiseLabelIso labels).backward point = ⟨point.fst,(labels
    point.fst).backward point.snd⟩ := by sorry
end
theorem publication_final_fin_cast_forward {first second : Nat} (same : first=second) (point : Fin first) : ((finLabelIso same).forward point).val = point.val := by sorry
theorem publication_final_fin_cast_backward {first second : Nat} (same : first=second) (point : Fin second) : ((finLabelIso same).backward point).val = point.val := by sorry
section

theorem publication_final_case_firstExitLayer_zero (hit : Fin 0 → Bool) : firstExitLayer 0 hit = ( none ) := by sorry
end
section

theorem publication_final_case_firstExitLayer_succ (depth : Nat) (hit : Fin (depth+1) → Bool) : firstExitLayer (depth+1) hit = ( if hit 0 = true then some 0 else (firstExitLayer
    depth (fun i => hit i.succ)).map Fin.succ ) := by sorry
end
section

theorem publication_final_case_levelSlotRootMarkFlag_mark : levelSlotRootMarkFlag .mark = ( true ) := by sorry
end
section

theorem publication_final_case_levelSlotRootMarkFlag_child : levelSlotRootMarkFlag .child = ( false ) := by sorry
end
section

theorem publication_final_case_levelSlotRootMarkFlag_filler : levelSlotRootMarkFlag .filler = ( false ) := by sorry
end
section

theorem publication_final_case_levelSlotRootChildFlag_mark : levelSlotRootChildFlag .mark = ( false ) := by sorry
end
section

theorem publication_final_case_levelSlotRootChildFlag_child : levelSlotRootChildFlag .child = ( true ) := by sorry
end
section

theorem publication_final_case_levelSlotRootChildFlag_filler : levelSlotRootChildFlag .filler = ( false ) := by sorry
end
section
variable {V : Type u}
theorem publication_final_case_levelSequentialSlotLabelFactor_nil (mu chi phi : Nat) (present : Bool) : levelSequentialSlotLabelFactor mu chi phi present [] = ( 1 ) := by sorry
end
section
variable {V : Type u}
theorem publication_final_case_levelSequentialSlotLabelFactor_cons (mu chi phi : Nat) (present : Bool) (signature : LevelSlotSignature) (rest : List LevelSlotSignature) :
    levelSequentialSlotLabelFactor mu chi phi present (signature::rest) = ( levelSlotMasterLabelFactor mu chi phi signature.size signature.markCount signature.childCount
    signature.absorbed present signature.rootColor * levelSequentialSlotLabelFactor (mu - signature.markCount) (chi - signature.childCount) (phi - levelSlotSignatureFiller
    signature) present rest ) := by sorry
end
section
variable {A : Type u} {B : Type w}
theorem publication_final_case_functionCandidates_nil [DecidableEq A] (values : List B) (defaultValue : B) : functionCandidates values defaultValue ([] : List A) = ( [fun _ =>
    defaultValue] ) := by sorry
end
section
variable {A : Type u} {B : Type w}
theorem publication_final_case_functionCandidates_cons [DecidableEq A] (values : List B) (defaultValue : B) (a : A) (xs : List A) : functionCandidates values defaultValue (a::xs) =
    ( (functionCandidates values defaultValue xs).flatMap (fun g => values.map (fun b x => if x = a then b else g x)) ) := by sorry
end
section
variable {A : Type u} {B : A → Type w}
theorem publication_final_case_piCandidates_nil [DecidableEq A] (values : ∀ a, List (B a)) (defaultValue : ∀ a, B a) : piCandidates values defaultValue [] = ( [defaultValue] ) :=
    by sorry
end
section
variable {A : Type u} {B : A → Type w}
theorem publication_final_case_piCandidates_cons [DecidableEq A] (values : ∀ a, List (B a)) (defaultValue : ∀ a, B a) (a : A) (xs : List A) : piCandidates values defaultValue
    (a::xs) = ( (piCandidates values defaultValue xs).flatMap (fun g => (values a).map (fun b => piSet g a b)) ) := by sorry
end
section

theorem publication_final_case_numericWeakCompositions_zero (total : Nat) : numericWeakCompositions 0 total = ( if total = 0 then [[]] else [] ) := by sorry
end
section

theorem publication_final_case_numericWeakCompositions_one (total : Nat) : numericWeakCompositions 1 total = ( [[total]] ) := by sorry
end
section

theorem publication_final_case_numericWeakCompositions_step (arity total : Nat) : numericWeakCompositions (arity+2) total = ( (List.range (total + 1)).flatMap (fun first =>
    (numericWeakCompositions (arity + 1) (total - first)).map (fun rest => first :: rest)) ) := by sorry
end
section
variable {V : Type u}
theorem publication_final_case_listNatMaximum_nil : listNatMaximum [] = ( 0 ) := by sorry
end
section
variable {V : Type u}
theorem publication_final_case_listNatMaximum_cons (n : Nat) (ns : List Nat) : listNatMaximum (n::ns) = ( max n (listNatMaximum ns) ) := by sorry
end
section

theorem publication_final_case_layerConePickerFold_nil : layerConePickerFold [] = ( [((0, 0, 0), 1)] ) := by sorry
end
section

theorem publication_final_case_layerConePickerFold_cons (kind : LayerConePickerKind) (rest : List LayerConePickerKind) : layerConePickerFold (kind::rest) = (
    layerConePickerConvolve (layerConePickerFold rest) (layerConePickerCells kind) ) := by sorry
end
section
variable {C : Type u}
theorem publication_final_case_layerPlainProductionChildRequests_nil (cones : FiniteListing C) (focus : C → Option C) (parent : LayerPlainProductionCacheData C) (query :
    LayerPlainProductionDescendingChild cones focus parent → LayerPlainProductionMemo focus → FiniteWeightedTable (Nat × Nat × Bool) × LayerPlainProductionMemo focus) (memo :
    LayerPlainProductionMemo focus) : layerPlainProductionChildRequests cones focus parent query [] memo = ( ([], memo) ) := by sorry
end
section
variable {C : Type u}
theorem publication_final_case_layerPlainProductionChildRequests_cons (cones : FiniteListing C)
    (focus : C → Option C) (parent : LayerPlainProductionCacheData C)
    (query : LayerPlainProductionDescendingChild cones focus parent →
      LayerPlainProductionMemo focus → FiniteWeightedTable (Nat × Nat × Bool) × LayerPlainProductionMemo focus) (entry : LayerPlainProductionDescendingChild cones focus parent × Int) (rest : FiniteWeightedTable (LayerPlainProductionDescendingChild cones focus parent)) (memo : LayerPlainProductionMemo focus) : layerPlainProductionChildRequests cones focus parent query (entry::rest) memo = (
  let queried := query entry.fst memo
  let suffix := layerPlainProductionChildRequests cones focus parent query rest queried.snd
  (weightedTableScale entry.snd (weightedTablePushforward (layerPlainKeyShift entry.fst.val.snd) queried.fst) ++
    suffix.fst, suffix.snd)
) := by sorry
end
section
variable {C : Type u}
theorem publication_final_case_layerPlainProductionMemoFind_nil (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C) :
    layerPlainProductionMemoFind cones focus cache [] = ( none ) := by sorry
end
section
variable {C : Type u}
theorem publication_final_case_layerPlainProductionMemoFind_cons (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (entry :
    LayerPlainProductionMemoEntry focus) (rest : LayerPlainProductionMemo focus) : layerPlainProductionMemoFind cones focus cache (entry::rest) = ( if
    layerPlainProductionEncodeCache cones entry.cache = layerPlainProductionEncodeCache cones cache then some entry.table else layerPlainProductionMemoFind cones focus cache rest )
    := by sorry
end
section

theorem publication_final_case_layerRefinedProductionClassesRawTable_nil (targets : Nat) (eligible : Bool) : layerRefinedProductionClassesRawTable targets eligible [] = ( [(([],
    0), 1)] ) := by sorry
end
section

theorem publication_final_case_layerRefinedProductionClassesRawTable_cons (targets : Nat) (eligible : Bool) (entry : (Nat × Bool) × Nat) (rest : LayerRefinedProductionClasses) :
    layerRefinedProductionClassesRawTable targets eligible (entry::rest) = ( weightedTableBind (layerRefinedProductionDegreeClassTable entry.fst.fst entry.snd targets entry.fst.snd
    eligible) (fun first => weightedTablePushforward (layerRefinedProductionJoinClassKeys first) (layerRefinedProductionClassesRawTable targets eligible rest)) ) := by sorry
end
section

theorem publication_final_case_layerRefinedProductionEscapeRawTable_nil : layerRefinedProductionEscapeRawTable [] = ( [(([], 0), 1)] ) := by sorry
end
section

theorem publication_final_case_layerRefinedProductionEscapeRawTable_cons (head : (Nat × Bool) × Nat) (tail : LayerRefinedProductionClasses) : layerRefinedProductionEscapeRawTable
    (head::tail) = ( weightedTableBind (layerRefinedProductionEscapeClassTable head.fst.fst head.snd head.fst.snd) (fun first => weightedTablePushforward
    (layerRefinedProductionJoinClassKeys first) (layerRefinedProductionEscapeRawTable tail)) ) := by sorry
end
section
variable {C : Type u}
theorem publication_final_case_layerRefinedProductionChildRequests_nil (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat) (parent : LayerRefinedProductionCacheData
    C) (query : LayerRefinedProductionDescendingChild cones focus ownerWidth parent → LayerRefinedProductionMemo cones focus ownerWidth → FiniteWeightedTable
    LayerRefinedProductionOutputKey × LayerRefinedProductionMemo cones focus ownerWidth) (memo : LayerRefinedProductionMemo cones focus ownerWidth) :
    layerRefinedProductionChildRequests cones focus ownerWidth parent query [] memo = ( ([], memo) ) := by sorry
end
section
variable {C : Type u}
theorem publication_final_case_layerRefinedProductionChildRequests_cons (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (parent : LayerRefinedProductionCacheData C)
    (query : LayerRefinedProductionDescendingChild cones focus ownerWidth parent →
      LayerRefinedProductionMemo cones focus ownerWidth →
        FiniteWeightedTable LayerRefinedProductionOutputKey × LayerRefinedProductionMemo cones focus ownerWidth) (entry : LayerRefinedProductionDescendingChild cones focus ownerWidth parent × Int) (rest : FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth parent)) (memo : LayerRefinedProductionMemo cones focus ownerWidth) : layerRefinedProductionChildRequests cones focus ownerWidth parent query (entry::rest) memo = (
  let queried := query entry.fst memo
  let suffix := layerRefinedProductionChildRequests cones focus ownerWidth parent query rest queried.snd
  (weightedTableScale entry.snd
    (weightedTablePushforward (layerRefinedProductionOutputShift entry.fst.val.snd) queried.fst) ++
      suffix.fst, suffix.snd)
) := by sorry
end
section
variable {C : Type u}
theorem publication_final_case_layerRefinedProductionMemoFind_nil (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C) :
    layerRefinedProductionMemoFind cones focus ownerWidth cache [] = ( none ) := by sorry
end
section
variable {C : Type u}
theorem publication_final_case_layerRefinedProductionMemoFind_cons (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (entry : LayerRefinedProductionMemoEntry cones focus ownerWidth) (rest : LayerRefinedProductionMemo cones focus ownerWidth) : layerRefinedProductionMemoFind cones focus
    ownerWidth cache (entry::rest) = ( if layerRefinedProductionEncodeCache cones entry.cache = layerRefinedProductionEncodeCache cones cache then some entry.table else
    layerRefinedProductionMemoFind cones focus ownerWidth cache rest ) := by sorry
end
section

theorem publication_final_case_layerProductionBooleanWords_zero : layerProductionBooleanWords 0 = ( [[]] ) := by sorry
end
section

theorem publication_final_case_layerProductionBooleanWords_succ (size : Nat) : layerProductionBooleanWords (size+1) = ( boolListing.elements.flatMap (fun head =>
    (layerProductionBooleanWords size).map (List.cons head)) ) := by sorry
end
section
variable {C : Type u}
theorem publication_final_unfold_layerPlainProductionMemoEvaluate_hit [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (memo : LayerPlainProductionMemo focus) (table : FiniteWeightedTable (Nat × Nat × Bool)) (found :
    layerPlainProductionMemoFind cones focus cache memo=some table) : layerPlainProductionMemoEvaluate cones focus cache valid memo = (table,memo) := by sorry
theorem publication_final_unfold_layerPlainProductionMemoEvaluate_miss [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (memo : LayerPlainProductionMemo focus) (missing : layerPlainProductionMemoFind cones focus cache memo=none) : layerPlainProductionMemoEvaluate cones focus cache valid memo = (
  let queried := layerPlainProductionChildRequests cones focus cache
    (fun child nextMemo => layerPlainProductionMemoEvaluate cones focus child.val.fst child.property.1 nextMemo)
    (layerPlainProductionCompactChildTable cones focus cache valid) memo
  let table := weightedTableCompact (layerPlainProductionZeroTable cones cache ++ queried.fst)
  (table, ⟨cache, valid, table⟩ :: queried.snd)
) := by sorry
end
section
variable {C : Type u}
theorem publication_final_unfold_layerPlainProductionRecursiveLookup [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (key : Nat × Nat × Bool) : layerPlainProductionRecursiveLookup cones focus cache valid key = (
    layerPlainProductionZeroLookup cones cache key + layerPlainProductionPrunedLookupStep cones focus cache valid (fun child childValid leaf => if smaller :
    layerPlainProductionCacheRemaining cones child < layerPlainProductionCacheRemaining cones cache then layerPlainProductionRecursiveLookup cones focus child childValid leaf else
    0) key ) := by sorry
end
section
variable {C : Type u} {F : Type}
theorem publication_final_unfold_layerRefinedProductionRecursiveTable [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat) (cache :
    LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache) : layerRefinedProductionRecursiveTable cones focus ownerWidth cache
    valid = ( weightedTableCompact (layerRefinedProductionZeroTable cones cache ++ weightedTableBind (layerRefinedProductionCompactChildTable cones focus ownerWidth cache valid)
    (fun child => weightedTablePushforward (layerRefinedProductionOutputShift child.val.snd) (layerRefinedProductionRecursiveTable cones focus ownerWidth child.val.fst
    child.property.1))) ) := by sorry
end
section
variable {C : Type u}
theorem publication_final_unfold_layerRefinedProductionPrunedMemoEvaluate_hit [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat) (cache :
    LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache) (memo : LayerRefinedProductionMemo cones focus ownerWidth) (table :
    FiniteWeightedTable LayerRefinedProductionOutputKey) (found : layerRefinedProductionMemoFind cones focus ownerWidth cache memo=some table) :
    layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth cache valid memo = (table,memo) := by sorry
theorem publication_final_unfold_layerRefinedProductionPrunedMemoEvaluate_miss [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (memo : LayerRefinedProductionMemo cones focus ownerWidth) (missing : layerRefinedProductionMemoFind cones focus ownerWidth cache memo=none) : layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth cache valid memo = (
  let queried := layerRefinedProductionChildRequests cones focus ownerWidth cache
    (fun child nextMemo => layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth
      child.val.fst child.property.1 nextMemo)
    (layerRefinedProductionPrunedChildTable cones focus ownerWidth cache valid) memo
  let table := weightedTableCompact (layerRefinedProductionZeroTable cones cache ++ queried.fst)
  (table, ⟨cache, valid, table⟩ :: queried.snd)
) := by sorry
end
section
variable {V : Type u} {W : Type v} {I : Type w}
theorem publication_final_native_tag_labels_value [DecidableEq V] [DecidableEq W] [DecidableEq I] (source : FiniteListing V) (target : FiniteListing W) (sourceTag : V → I)
    (targetTag : W → I) (same : ∀ color, (source.elements.filter (fun vertex => decide (sourceTag vertex = color))).length = (target.elements.filter (fun vertex => decide
    (targetTag vertex = color))).length) (buckets : ∀ color, (nativeTagFiberListing source sourceTag color).elements.length = (nativeTagFiberListing target targetTag
    color).elements.length) : (nativeEqualTagLabels source target sourceTag targetTag same).val = (tagFiberCoordinates sourceTag).trans ((fiberwiseLabelIso (fun color =>
    nativeEqualSizeLabels (nativeTagFiberListing source sourceTag color) (nativeTagFiberListing target targetTag color) (buckets color))).trans (tagFiberCoordinates
    targetTag).symm) := by sorry
end
theorem publication_final_distinct_children_nil : layerFocusShapeDistinctChildren [] = [] := by sorry
theorem publication_final_distinct_children_present (child : LayerFocusShapeCode) (children : List LayerFocusShapeCode) (present : child ∈ layerFocusShapeDistinctChildren children)
    : layerFocusShapeDistinctChildren (child::children) = layerFocusShapeDistinctChildren children := by sorry
theorem publication_final_distinct_children_absent (child : LayerFocusShapeCode) (children : List LayerFocusShapeCode) (absent : child ∉ layerFocusShapeDistinctChildren children) :
    layerFocusShapeDistinctChildren (child::children) = child::layerFocusShapeDistinctChildren children := by sorry
section
variable {C : Type u}
theorem publication_final_value_layerRefinedProductionRecursiveChildObservation [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (parent : LayerRefinedProductionCacheData C) (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat)
    (child : LayerRefinedProductionDescendingChild cones focus ownerWidth parent) : layerRefinedProductionRecursiveChildObservation cones focus ownerWidth parent key histogram child = (
  layerPlainProductionShiftLookup child.val.snd key
    (fun leaf => weightedTableObservation
      (layerRefinedProductionRecursiveTable cones focus ownerWidth child.val.fst child.property.1)
      (layerRefinedProductionOutputTest leaf histogram))
) := by sorry
end
section
variable {C : Type u}
theorem publication_final_value_layerPlainProductionChildObservation (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (lookup : LayerPlainProductionLookup focus) (key : Nat × Nat × Bool)
    (child : LayerPlainProductionDescendingChild cones focus cache) : layerPlainProductionChildObservation cones focus cache lookup key child = (
  layerPlainProductionShiftLookup child.val.snd key (lookup child.val.fst child.property.1)
) := by sorry
end
section

theorem publication_final_value_layerFocusShapeChildPermutationWeight (children : List LayerFocusShapeCode)
                (equal : LayerFocusShapeCode → LayerFocusShapeCode → Bool)
                (correct : ∀ first second, equal first second = true ↔ first = second) :
                layerFocusShapeChildPermutationWeight children =
                  ((layerFocusShapeDistinctChildren children).map (fun code =>
                    Factorial (children.countP (fun child => equal child code)))).prod := by sorry
end
section
variable {C : Type u}
theorem publication_final_value_layerFocusShapeLabelAllocation [DecidableEq C] (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (targetTag : C → Bool × Bool)
    (same : ∀ color, layerFocusShapeClassPopulation code color =
      (cones.elements.filter (fun vertex => decide (targetTag vertex = color))).length) : layerFocusShapeLabelAllocation code cones targetTag same = (
  nativeEqualTagLabels (layerFocusShapeVertexListing code) cones (layerFocusShapeClassTag code) targetTag same
) := by sorry
end
theorem publication_final_case_layerConePickerRegimeKey_first : layerConePickerRegimeKey .first = ((0,0,1)) := by sorry
theorem publication_final_case_layerConePickerRegimeKey_unconstrained (direct : Bool) : layerConePickerRegimeKey (.unconstrained direct) = ((1,0,bitValue direct)) := by sorry
theorem publication_final_case_layerConePickerRegimeKey_pinned (direct : Bool) : layerConePickerRegimeKey (.pinned direct) = ((0,1,bitValue direct)) := by sorry
theorem publication_final_case_layerConePickerRegimeKey_singleton : layerConePickerRegimeKey .singleton = ((0,0,0)) := by sorry
theorem publication_final_case_layerFocusShapeCodes_zero : layerFocusShapeCodes 0 = (([] : List LayerFocusShapeCode)) := by sorry
theorem publication_final_case_layerFocusShapeCodes_succ (size : Nat) : layerFocusShapeCodes (size+1) = ((layerFocusShapeChildMultisets (layerFocusShapePool size) size).map
    LayerFocusShapeCode.node) := by sorry
theorem publication_final_case_layerFocusShapeNonrootAddresses_node (children : List LayerFocusShapeCode) : layerFocusShapeNonrootAddresses (.node children) =
    (layerFocusShapeChildAddresses 0 children) := by sorry
theorem publication_final_case_layerFocusShapePool_zero : layerFocusShapePool 0 = (([] : List LayerFocusShapeCode)) := by sorry
theorem publication_final_case_layerFocusShapePool_succ (size : Nat) : layerFocusShapePool (size+1) = (layerFocusShapePool size ++ (layerFocusShapeChildMultisets
    (layerFocusShapePool size) size).map LayerFocusShapeCode.node) := by sorry
theorem publication_final_case_layerFocusShapeChildMultisets_nil (budget : Nat) : layerFocusShapeChildMultisets [] budget = (if budget=0 then [[]] else []) := by sorry
theorem publication_final_case_layerFocusShapeChildMultisets_cons (child : LayerFocusShapeCode) (pool : List LayerFocusShapeCode) (budget : Nat) : layerFocusShapeChildMultisets
    (child::pool) budget = ((List.range (budget / layerFocusShapeSize child + 1)).flatMap (fun count => (layerFocusShapeChildMultisets pool (budget-count*layerFocusShapeSize
    child)).map (fun rest => List.replicate count child ++ rest))) := by sorry
theorem publication_final_case_layerFocusShapeSize_node (children : List LayerFocusShapeCode) : layerFocusShapeSize (.node children) = (1+layerFocusShapeChildrenSize children) :=
    by sorry
theorem publication_final_case_layerFocusShapeChildrenSize_nil : layerFocusShapeChildrenSize [] = (0) := by sorry
theorem publication_final_case_layerFocusShapeChildrenSize_cons (child : LayerFocusShapeCode) (children : List LayerFocusShapeCode) : layerFocusShapeChildrenSize (child::children)
    = (layerFocusShapeSize child+layerFocusShapeChildrenSize children) := by sorry
theorem publication_final_case_layerFocusShapeAddresses_node (children : List LayerFocusShapeCode) : layerFocusShapeAddresses (.node children) = ([] ::
    layerFocusShapeChildAddresses 0 children) := by sorry
theorem publication_final_case_layerFocusShapeChildAddresses_nil (next : Nat) : layerFocusShapeChildAddresses next [] = (([] : List (List Nat))) := by sorry
theorem publication_final_case_layerFocusShapeChildAddresses_cons (next : Nat) (child : LayerFocusShapeCode) (children : List LayerFocusShapeCode) : layerFocusShapeChildAddresses
    next (child::children) = ((layerFocusShapeAddresses child).map (fun path => next::path) ++ layerFocusShapeChildAddresses (next+1) children) := by sorry
theorem publication_final_case_layerFocusShapeAutomorphismWeight_node (children : List LayerFocusShapeCode) : layerFocusShapeAutomorphismWeight (.node children) =
    (layerFocusShapeChildPermutationWeight children * layerFocusShapeChildAutomorphismProduct children) := by sorry
theorem publication_final_case_layerFocusShapeChildAutomorphismProduct_nil : layerFocusShapeChildAutomorphismProduct [] = (1) := by sorry
theorem publication_final_case_layerFocusShapeChildAutomorphismProduct_cons (child : LayerFocusShapeCode) (children : List LayerFocusShapeCode) :
    layerFocusShapeChildAutomorphismProduct (child::children) = (layerFocusShapeAutomorphismWeight child * layerFocusShapeChildAutomorphismProduct children) := by sorry
theorem publication_final_first_cell_value (targets : Nat) (oldClass eligible : Bool) : (layerPlainProductionFirstCell targets oldClass eligible).val = (oldClass,false) := by sorry
theorem publication_final_fallback_row_value (total targets : Nat) (oldClass eligible : Bool) (cell : LayerPlainProductionCell targets oldClass eligible) :
    ((layerPlainPrunedRowFallback total targets oldClass eligible).val cell).val = (if cell = layerPlainProductionFirstCell targets oldClass eligible then total else 0) := by sorry
theorem publication_final_bareiss_select_read_none (size pivot : Nat) (array : List (List Int)) (read : electionT2BareissSourceRead array pivot pivot = none) :
    electionT2BareissSourceSelect size pivot array = none := by sorry
theorem publication_final_bareiss_select_diagonal (size pivot : Nat) (array : List (List Int)) (diagonal : Int) (read : electionT2BareissSourceRead array pivot pivot = some
    diagonal) (nonzero : diagonal≠0) : electionT2BareissSourceSelect size pivot array = some (some (array,1)) := by sorry
theorem publication_final_bareiss_select_find_none (size pivot : Nat) (array : List (List Int)) (read : electionT2BareissSourceRead array pivot pivot = some 0) (find :
    electionT2BareissSourceFindPivot pivot (electionT2BareissSourceLowerRange size pivot) array = none) : electionT2BareissSourceSelect size pivot array = none := by sorry
theorem publication_final_bareiss_select_no_pivot (size pivot : Nat) (array : List (List Int)) (read : electionT2BareissSourceRead array pivot pivot = some 0) (find :
    electionT2BareissSourceFindPivot pivot (electionT2BareissSourceLowerRange size pivot) array = some none) : electionT2BareissSourceSelect size pivot array = some none := by
    sorry
theorem publication_final_bareiss_select_swap_none (size pivot : Nat) (array : List (List Int)) (row : Nat) (read : electionT2BareissSourceRead array pivot pivot = some 0) (find :
    electionT2BareissSourceFindPivot pivot (electionT2BareissSourceLowerRange size pivot) array = some (some row)) (swap : electionT2BareissSourceSwap array pivot row = none) :
    electionT2BareissSourceSelect size pivot array = none := by sorry
theorem publication_final_bareiss_select_swap_some (size pivot : Nat) (array : List (List Int)) (row : Nat) (selected : List (List Int)) (read : electionT2BareissSourceRead array
    pivot pivot = some 0) (find : electionT2BareissSourceFindPivot pivot (electionT2BareissSourceLowerRange size pivot) array = some (some row)) (swap : electionT2BareissSourceSwap
    array pivot row = some selected) : electionT2BareissSourceSelect size pivot array = some (some (selected,-1)) := by sorry
theorem publication_final_scc_word_every (word : List Nat) : electionSCCSourceWordCount .every word = electionAllValidSourceWordCount word := by sorry
theorem publication_final_scc_word_some (word : List Nat) : electionSCCSourceWordCount .some word = electionSomeSourceWordCount word := by sorry
theorem publication_final_block_counter_row (word : List (Nat × List Nat)) : electionT2EqSourceBlockCounterRow word = if word.length=1 then [(word.headD (0,[]),1)] else if
    electionT2EqSourceUnitBlockGuard word then weightedTablePushforward electionT2UnitPayloadNode (standaloneValidHeaderBlockRow (electionT2EqFixedMasses word)) else
    electionT2EqSourceGenericBlockOutputTable (finListing word.length) (fun i => word[i.val]'i.isLt) := by sorry
theorem publication_final_zero_histogram_index {U : Type} (vertices : FiniteListing U) : 0 < vertices.elements.length+1 := by sorry
theorem publication_final_literal_level_zero_bound (size : Nat) : 0 < size+3 := by sorry
theorem publication_final_literal_level_one_bound (size : Nat) : 1 < size+3 := by sorry
theorem publication_final_literal_level_two_bound (size : Nat) : 2 < size+3 := by sorry
theorem publication_final_marked_step_skip {S : Type} (dag : Nat → S → StandaloneEverywhereDAGTable × S) (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S) (n k i : Nat)
    (current : StandaloneValidHeaderFMMMarkedTable × S) (skip : standaloneValidHeaderFMMMarkedSkip n k i) : standaloneValidHeaderFMMMarkedStep dag marked n k i current = ( current
    ) := by sorry
theorem publication_final_marked_step_neither {S : Type} (dag : Nat → S → StandaloneEverywhereDAGTable × S) (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S) (n k i :
    Nat) (current : StandaloneValidHeaderFMMMarkedTable × S) (skip : ¬standaloneValidHeaderFMMMarkedSkip n k i) (isolate : ¬1≤i) (lower : ¬k<n) : standaloneValidHeaderFMMMarkedStep
    dag marked n k i current = ( current ) := by sorry
theorem publication_final_marked_step_isolated {S : Type} (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S)
    (n k i : Nat) (current : StandaloneValidHeaderFMMMarkedTable × S)
    (skip : ¬standaloneValidHeaderFMMMarkedSkip n k i) (isolate : 1≤i) (lower : ¬k<n) :
    standaloneValidHeaderFMMMarkedStep dag marked n k i current = (
        let child := dag (n-k) current.2
        (standaloneValidHeaderFMMMarkedIsolatedRows n k i child.1 current.1,child.2)
    ) := by sorry
theorem publication_final_marked_step_remainder {S : Type} (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S)
    (n k i : Nat) (current : StandaloneValidHeaderFMMMarkedTable × S)
    (skip : ¬standaloneValidHeaderFMMMarkedSkip n k i) (isolate : ¬1≤i) (lower : k<n) :
    standaloneValidHeaderFMMMarkedStep dag marked n k i current = (
        let child := marked (n-k) current.2
        (standaloneValidHeaderFMMMarkedRemainderRows n k i child.1 current.1,child.2)
    ) := by sorry
theorem publication_final_marked_step_both {S : Type} (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S)
    (n k i : Nat) (current : StandaloneValidHeaderFMMMarkedTable × S)
    (skip : ¬standaloneValidHeaderFMMMarkedSkip n k i) (isolate : 1≤i) (lower : k<n) :
    standaloneValidHeaderFMMMarkedStep dag marked n k i current = (
        let child := dag (n-k) current.2
        let isolated := (standaloneValidHeaderFMMMarkedIsolatedRows n k i child.1 current.1,child.2)
        let tail := marked (n-k) isolated.2
        (standaloneValidHeaderFMMMarkedRemainderRows n k i tail.1 isolated.1,tail.2)
    ) := by sorry
theorem publication_final_a_row_nil (n c : Nat) (table : FiniteWeightedTable Nat) (state : StandaloneValidHeaderFMMSSDState) : standaloneValidHeaderFMMARowQuery n ([],c) table
    state = (table,state) := by sorry
theorem publication_final_a_row_cons (n k g c : Nat) (rest : List (Nat × Nat))
    (table : FiniteWeightedTable Nat) (state : StandaloneValidHeaderFMMSSDState) :
    standaloneValidHeaderFMMARowQuery n ((k,g)::rest,c) table state =
      let labels := (flatMarkedLabelsNative (n-2) (flatMarkedLabelGroups ((k,g)::rest) c)).getD 0
      let core := standaloneEverywhereFlatStrongQuery c state.dag
      let shells := standaloneValidHeaderFMMShellQuery ((k,g)::rest) c 0 true ⟨core.2,state.ssd⟩
      let base := labels*core.1.toNat*shells.1
      let cone := standaloneValidHeaderFMMConeDegreeQuery (1+k) shells.2
      (standaloneValidHeaderFMMAMerge base cone.1 table,cone.2) := by sorry
theorem publication_final_ssd_query_hit (n : Nat) (state : StandaloneValidHeaderFMMSSDState) (table : StandaloneEverywhereDAGTable) (hit : state.ssd.lookup n = some table) :
    standaloneValidHeaderFMMSSDQuery n state = (table,state) := by sorry
theorem publication_final_ssd_query_miss (n : Nat) (state : StandaloneValidHeaderFMMSSDState)
    (miss : state.ssd.lookup n = none) :
    standaloneValidHeaderFMMSSDQuery n state =
      let fresh := standaloneValidHeaderFMMSSDFresh n state.dag
      (fresh.1,standaloneValidHeaderFMMSSDStore n fresh.1 ⟨fresh.2,state.ssd⟩) := by sorry
section
variable {Other : Type}
theorem publication_final_last_shape_nil (n : Nat) (shape : List (Nat × Nat) × Nat) (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (empty :
    shape.1.reverse = []) : standaloneValidHeaderFMMIsLastShapeQuery n shape table cache = (table,cache) := by sorry
theorem publication_final_last_shape_positive (n k g : Nat) (shape : List (Nat × Nat) × Nat) (front : List (Nat × Nat))
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (reversed : shape.1.reverse = (k,g)::front) (positive : 1≤k) :
    standaloneValidHeaderFMMIsLastShapeQuery n shape table cache =
      let core := lastCoreQuery shape.2 cache
      standaloneValidHeaderFMMIsLastRowsQuery shape.1 shape.2 (1+k)
        ((flatMarkedLabelsNative (n-3) (flatMarkedLastConeLabelGroups front.reverse k g shape.2)).getD 0*core.1) table core.2 := by sorry
theorem publication_final_last_shape_zero (n k g : Nat) (shape : List (Nat × Nat) × Nat) (front : List (Nat × Nat)) (table : FiniteWeightedTable Nat) (cache :
    StandaloneValidHeaderFMMSMSharedCache Other) (reversed : shape.1.reverse = (k,g)::front) (absent : ¬1≤k) : standaloneValidHeaderFMMIsLastShapeQuery n shape table cache =
    (table,cache) := by sorry
theorem publication_final_m_shape_item_nil (n c : Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    standaloneValidHeaderFMMMShapeItemQuery n ([],c) table cache = (table,cache) := by sorry
theorem publication_final_m_shape_item_cons (n k g c : Nat) (rest : List (Nat × Nat)) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (cache :
    StandaloneValidHeaderFMMSMSharedCache Other) : standaloneValidHeaderFMMMShapeItemQuery n ((k,g)::rest,c) table cache = standaloneValidHeaderFMMMShapeQuery n k g rest c table
    cache := by sorry
theorem publication_final_m_shape_nil (n k g c : Nat) (rest : List (Nat × Nat))
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (empty : rest.reverse = []) :
    standaloneValidHeaderFMMMShapeQuery n k g rest c table cache =
      let prepared := standaloneValidHeaderFMMMShapePreparedQuery n k g rest c table cache
      if 1≤k then standaloneValidHeaderFMMMSingleRowsQuery n k g c prepared.2.1 prepared.2.2 else prepared.2 := by sorry
theorem publication_final_m_shape_cons (n k g c lastK lastG : Nat) (rest front : List (Nat × Nat))
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (reversed : rest.reverse = (lastK,lastG)::front) :
    standaloneValidHeaderFMMMShapeQuery n k g rest c table cache =
      let prepared := standaloneValidHeaderFMMMShapePreparedQuery n k g rest c table cache
      standaloneValidHeaderFMMMLastSharedShapeQuery n k g front.reverse lastK lastG c prepared.1 prepared.2.1 prepared.2.2 := by sorry
end
theorem publication_final_shell_factor_nil (c : Nat) : flatMarkedManuscriptShellFactorWord c [] = [] := by sorry
theorem publication_final_shell_factor_cons (c k g : Nat) (rest : List (Nat × Nat)) :
    flatMarkedManuscriptShellFactorWord c ((k,g)::rest) =
      let pool := c+(rest.map Prod.snd).sum
      ((flatMarkedConeNative (1+k)).toNat * flatMarkedLimboNative g pool * (2^pool-(if g=0 then 1 else 0))) ::
        flatMarkedManuscriptShellFactorWord c rest := by sorry
theorem publication_final_shape_source_zero (prefixKg : List (Nat × Nat)) : flatMarkedShapeSourceRec 0 prefixKg = [] := by sorry
theorem publication_final_shape_source_succ (rem : Nat) (prefixKg : List (Nat × Nat)) : flatMarkedShapeSourceRec (rem+1) prefixKg = (if prefixKg.isEmpty then [] else
    [(prefixKg,rem+1)]) ++ ((List.range rem).flatMap (fun k => (List.range (rem-k)).flatMap (fun g => flatMarkedShapeSourceRec (rem-k-g) (prefixKg++[(k,g)])))) := by sorry
section
variable {V : Type u}
theorem publication_final_fresh_sink_none (edges : V → V → Prop) (marks : V → Prop) (b : Option V) : freshSinkRelation edges marks none b = False := by sorry
theorem publication_final_fresh_sink_some_none (edges : V → V → Prop) (marks : V → Prop) (a : V) : freshSinkRelation edges marks (some a) none = marks a := by sorry
theorem publication_final_fresh_sink_some_some (edges : V → V → Prop) (marks : V → Prop) (a b : V) : freshSinkRelation edges marks (some a) (some b) = edges a b := by sorry
end
theorem publication_final_counter_subsets_nil : standaloneUnlabeledCounterSubsets [] = [[]] := by sorry
theorem publication_final_counter_subsets_cons (length available : Nat) (rows : List (Nat × Nat)) : standaloneUnlabeledCounterSubsets ((length,available)::rows) =
    (standaloneUnlabeledCounterSubsets rows).flatMap (fun rest => (List.finRange (available+1)).map (fun selected => List.replicate selected.val length ++ rest)) := by sorry
theorem publication_final_last_loop_nil (c lastIndex sufg w : Nat) (state : StandaloneValidHeaderFMMSSDState) : standaloneValidHeaderFMMMLastLoopQuery [] c lastIndex sufg w state =
    (w,state) := by sorry
theorem publication_final_last_loop_cons (cell : (Nat × Nat) × Nat) (rest : List ((Nat × Nat) × Nat))
    (c lastIndex sufg w : Nat) (state : StandaloneValidHeaderFMMSSDState) :
    standaloneValidHeaderFMMMLastLoopQuery (cell::rest) c lastIndex sufg w state =
      let factor := standaloneValidHeaderFMMMLastFactorQuery c lastIndex sufg cell state
      standaloneValidHeaderFMMMLastLoopQuery rest c lastIndex (sufg+cell.1.2) (w*factor.1) factor.2 := by sorry
theorem publication_final_last_rows_nil (mult w : Nat) (cone : FiniteWeightedTable Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) :
    standaloneValidHeaderFMMMLastRows mult w cone [] table = table := by sorry
theorem publication_final_last_rows_cons (mult w : Nat) (cone : FiniteWeightedTable Nat) (entry : Nat × Int) (rest : FiniteWeightedTable Nat) (table : FiniteWeightedTable
    StandaloneValidHeaderFMMP2bMKey) : standaloneValidHeaderFMMMLastRows mult w cone (entry::rest) table = standaloneValidHeaderFMMMLastRows mult w cone rest
    (standaloneValidHeaderFMMMCoreDegreeRows entry.1 ((mult:Int)*(w:Int)*entry.2) cone table) := by sorry
section
variable {Other : Type u}
theorem publication_final_marked_cache_nil : standaloneValidHeaderFMMMarkedCacheView ([] : StandaloneValidHeaderFMMMarkedSharedCache Other) = [] := by sorry
theorem publication_final_marked_cache_dag (key : String × Nat) (table : StandaloneEverywhereDAGTable) (rest : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMMarkedCacheView ((key,.inl table)::rest) = standaloneValidHeaderFMMMarkedCacheView rest := by sorry
theorem publication_final_marked_cache_keep (n : Nat) (table : StandaloneValidHeaderFMMMarkedTable) (rest : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMMarkedCacheView ((("m3",n),.inr (.inl table))::rest) = (n,table)::standaloneValidHeaderFMMMarkedCacheView rest := by sorry
theorem publication_final_marked_cache_drop (key : String × Nat) (table : StandaloneValidHeaderFMMMarkedTable) (rest : StandaloneValidHeaderFMMMarkedSharedCache Other) (different :
    key.1≠"m3") : standaloneValidHeaderFMMMarkedCacheView ((key,.inr (.inl table))::rest) = standaloneValidHeaderFMMMarkedCacheView rest := by sorry
theorem publication_final_marked_cache_other (key : String × Nat) (payload : Other) (rest : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMMarkedCacheView ((key,.inr (.inr payload))::rest) = standaloneValidHeaderFMMMarkedCacheView rest := by sorry
end
section
variable {Other : Type}
theorem publication_final_sm_query_hit (n : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) (hit : cache.lookup
    ("sm3",n)=some (.inr (.inr (.inl table)))) : standaloneValidHeaderFMMSMQuery n cache = (table,cache) := by sorry
theorem publication_final_sm_query_miss (n : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (absent : ∀ table : StandaloneValidHeaderFMMSingleSourceMarkedTable, cache.lookup ("sm3",n)≠some (.inr (.inr (.inl table)))) :
    standaloneValidHeaderFMMSMQuery n cache =
      let fresh := standaloneValidHeaderFMMSingleSourceMarkedFromM3 n cache
      (fresh.1,standaloneValidHeaderFMMSMStore n fresh.1 fresh.2) := by sorry
end
theorem publication_final_sigma_reindex_forward {I : Type u} {J : Type w} (labels : LabelIso I J) (fiber : J → Type z) (data : Sigma (fun i => fiber (labels.forward i))) :
    (dependentSigmaReindexLabels labels fiber).forward data = ⟨labels.forward data.fst,data.snd⟩ := by sorry
theorem publication_final_actual_branch_graph {U : Type} (graph : {G : Sum (Fin 2) U → Sum (Fin 2) U → Prop // ElectionSPActualNonemptyParallelBranch G}) :
    (electionSPActualBranchConnectedGraph graph).val = graph.val := by sorry
theorem publication_final_physical_phase_neg {degree : Nat} (phase : Fin degree) : (electionRMTPhysicalPhaseNeg phase).val = (degree-phase.val)%degree := by sorry
theorem publication_final_stage_bounded_equal (mass : Nat) (previous : ElectionSPNumericPriorStages mass) (profile : NumericCycleProfile) (same : numericCycleProfileWeight
    profile=mass) (next : NumericCycleProfile) (bounded : numericCycleProfileWeight next ≤ numericCycleProfileWeight profile) (equal : numericCycleProfileWeight next=mass) (mode :
    Bool) (state : ElectionOriginalBlockFiniteState) : electionSPNumericStageBoundedSeries mass previous profile same next bounded mode state = electionSPNumericStageSeries mass
    previous next equal mode state := by sorry
theorem publication_final_stage_bounded_lower (mass : Nat) (previous : ElectionSPNumericPriorStages mass) (profile : NumericCycleProfile) (same : numericCycleProfileWeight
    profile=mass) (next : NumericCycleProfile) (bounded : numericCycleProfileWeight next ≤ numericCycleProfileWeight profile) (below : numericCycleProfileWeight next < mass) (mode
    : Bool) (state : ElectionOriginalBlockFiniteState) : electionSPNumericStageBoundedSeries mass previous profile same next bounded mode state = (previous
    (numericCycleProfileWeight next) below).series next rfl mode state := by sorry
theorem publication_final_stage_series (mass : Nat) (previous : ElectionSPNumericPriorStages mass) (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile=mass)
    (exchange : Bool) (state : ElectionOriginalBlockFiniteState) : electionSPNumericStageSeries mass previous profile same exchange state = electionSPNumericGuardedSeriesOperator
    profile (fun next smaller mode native => (previous (numericCycleProfileWeight next) (Nat.lt_of_lt_of_eq smaller same)).gamma next rfl mode native) exchange state := by sorry
theorem publication_final_stage_sets (mass : Nat) (previous : ElectionSPNumericPriorStages mass) (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile=mass)
    (exchange : Bool) (code : ElectionSPFiniteNetworkState) : electionSPNumericStageSets mass previous profile same exchange code = electionSPNumericGuardedSetOperator profile
    (electionSPNumericStageBoundedSeries mass previous profile same) (fun next smaller mode native => (previous (numericCycleProfileWeight next) (Nat.lt_of_lt_of_eq smaller
    same)).sets next rfl mode native) exchange code := by sorry
theorem publication_final_stage_gamma (mass : Nat) (previous : ElectionSPNumericPriorStages mass) (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile=mass)
    (exchange : Bool) (code : ElectionSPFiniteNetworkState) : electionSPNumericStageGamma mass previous profile same exchange code = ((electionSPFixedPoleFlagsListing
    exchange).elements.map (fun flags => ((electionSPGammaFlagAcceptedNativeListing flags code.val).elements.map (fun native => electionSPNumericStageSets mass previous profile
    same exchange native.val)).sum)).sum - electionSPNumericStageSeries mass previous profile same exchange code.val - electionSPNumericUnitNativeBase profile code.val := by sorry
theorem publication_final_mass_step_series (mass : Nat) (previous : ElectionSPNumericPriorStages mass) : (electionSPNumericMassStageStep mass previous).series =
    electionSPNumericStageSeries mass previous := by sorry
theorem publication_final_mass_step_sets (mass : Nat) (previous : ElectionSPNumericPriorStages mass) : (electionSPNumericMassStageStep mass previous).sets =
    electionSPNumericStageSets mass previous := by sorry
theorem publication_final_mass_step_gamma (mass : Nat) (previous : ElectionSPNumericPriorStages mass) : (electionSPNumericMassStageStep mass previous).gamma =
    electionSPNumericStageGamma mass previous := by sorry
section
variable {V : Type u} {Q : Type v}
theorem publication_final_inflation_graph_data_internal {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} (entryIn : ∀ q, label (entry q)=q) (graph : SingleEntryInflationGraph
    outer label entry) (a b : V) : (singleEntryInflationGraphToData entryIn graph).internal a b = (label a=label b ∧ graph.val a b) := by sorry
theorem publication_final_inflation_graph_data_outgoing {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} (entryIn : ∀ q, label (entry q)=q) (graph : SingleEntryInflationGraph
    outer label entry) (a : V) (q : Q) : (singleEntryInflationGraphToData entryIn graph).outgoing a q = (label a≠q ∧ graph.val a (entry q)) := by sorry
end
theorem publication_final_pole_index (mobile poles : Nat) (pole : Fin poles) : (electionMSOPoleIndex mobile poles pole).val = mobile+pole.val := by sorry
section
variable {V : Type u}
theorem publication_final_focus_iterate_zero (E : V → V → Prop) (h x : V) : FocusIterate E h 0 x = some x := by sorry
theorem publication_final_focus_iterate_succ (E : V → V → Prop) (h x : V) (n : Nat) : FocusIterate E h (n+1) x = (FocusIterate E h n x).bind (FocusNext E h) := by sorry
end
section
variable {K : Type u} [DecidableEq K]
theorem publication_final_unique_keys_nil : uniqueTermKeys ([] : List K) = [] := by sorry
theorem publication_final_unique_keys_cons (key : K) (keys : List K) : uniqueTermKeys (key::keys) = if key ∈ uniqueTermKeys keys then uniqueTermKeys keys else key::uniqueTermKeys
    keys := by sorry
end
section
variable {U : Type}
theorem publication_final_spine_evaluate_atom (factor : ElectionSPTerminalIrreducibleFactor U) : electionSPPhysicalSeriesSpineEvaluate (.atom factor) = factor.val := by sorry
theorem publication_final_spine_evaluate_snoc (frame : ElectionSPSeriesSpineFrame U) (initial : ElectionSPPhysicalSeriesSpine (ElectionSPSeriesSpinePrefixInterior frame)) (last :
    ElectionSPTerminalIrreducibleFactor (ElectionSPSeriesSpineFinalInterior frame)) : electionSPPhysicalSeriesSpineEvaluate (.snoc frame initial last) = electionSPSeriesSpineJoin
    frame (electionSPPhysicalSeriesSpineEvaluate initial) last.val := by sorry
theorem publication_final_spine_reverse_atom (factor : ElectionSPTerminalIrreducibleFactor U) : electionSPPhysicalSpineReverse (.atom factor) = .atom
    (electionSPSeriesFactorPoleSwap factor) := by sorry
theorem publication_final_spine_reverse_snoc (frame : ElectionSPSeriesSpineFrame U) (initial : ElectionSPPhysicalSeriesSpine (ElectionSPSeriesSpinePrefixInterior frame)) (last :
    ElectionSPTerminalIrreducibleFactor (ElectionSPSeriesSpineFinalInterior frame)) : electionSPPhysicalSpineReverse (.snoc frame initial last) = electionSPPhysicalSpineConcat
    (electionSPPhysicalSpineReverse initial) (electionSPSeriesReverseFrame frame) (.atom (electionSPSeriesFactorPoleSwap last)) (electionSPSeriesReverseFirstLabels frame)
    (electionSPSeriesReverseLastLabels frame) := by sorry
theorem publication_final_spine_word_atom (factor : ElectionSPTerminalIrreducibleFactor U) : electionSPSeriesSpineFactorWord (.atom factor) = [electionOriginalBlockFiniteCode
    factor.val (.inl 0) (.inl 1)] := by sorry
theorem publication_final_spine_word_snoc (frame : ElectionSPSeriesSpineFrame U) (initial : ElectionSPPhysicalSeriesSpine (ElectionSPSeriesSpinePrefixInterior frame)) (last :
    ElectionSPTerminalIrreducibleFactor (ElectionSPSeriesSpineFinalInterior frame)) : electionSPSeriesSpineFactorWord (.snoc frame initial last) = electionSPSeriesSpineFactorWord
    initial ++ [electionOriginalBlockFiniteCode last.val (.inl 0) (.inl 1)] := by sorry
theorem publication_final_spine_native_atom (factor : ElectionSPTerminalIrreducibleFactor U) : electionSPSeriesSpineNative (.atom factor) = electionOriginalBlockFiniteCode
    factor.val (.inl 0) (.inl 1) := by sorry
theorem publication_final_spine_native_snoc (frame : ElectionSPSeriesSpineFrame U) (initial : ElectionSPPhysicalSeriesSpine (ElectionSPSeriesSpinePrefixInterior frame)) (last :
    ElectionSPTerminalIrreducibleFactor (ElectionSPSeriesSpineFinalInterior frame)) : electionSPSeriesSpineNative (.snoc frame initial last) = electionOriginalExecutableGlueState
    true (electionSPSeriesSpineNative initial) (electionOriginalBlockFiniteCode last.val (.inl 0) (.inl 1)) := by sorry
theorem publication_final_canonical_factor_tags (frame : ElectionSPCanonicalNodeFrame U) (first : (C : Quotient frame.partition) → ElectionSPCanonicalPhysicalCode
    (ElectionSPCanonicalFirstInterior frame C)) (second : (C : Quotient frame.partition) → ElectionSPCanonicalPhysicalCode (ElectionSPCanonicalSecondInterior frame C)) :
    electionSPCanonicalAllOriginalFactorTags (.node frame first second) = (∀ C, electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
    (electionOriginalBlockFiniteCode (electionSPCanonicalSeriesAssemble frame C (electionSPCanonicalPhysicalEvaluate (first C)) (electionSPCanonicalPhysicalEvaluate (second C)))
    (.inl 0) (.inl 1))) ∈ [2,4,10,12,14] ∧ electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode
    (electionSPCanonicalPhysicalEvaluate (first C)) (.inl 0) (.inl 1))) ∈ [2,4,10,12,14] ∧ electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
    (electionOriginalBlockFiniteCode (electionSPCanonicalPhysicalEvaluate (second C)) (.inl 0) (.inl 1))) ∈ [2,4,10,12,14] ∧ electionSPCanonicalAllOriginalFactorTags (first C) ∧
    electionSPCanonicalAllOriginalFactorTags (second C)) := by sorry
end
theorem publication_final_network_state_unit : electionSPExecutableNetworkState .unit = electionSPExecutableSeedState none := by sorry
theorem publication_final_network_state_edge (state : Fin 3) : electionSPExecutableNetworkState (.edge state) = electionSPExecutableSeedState (some state) := by sorry
theorem publication_final_network_state_parallel (first second : ElectionSPNetworkExpression) : electionSPExecutableNetworkState (.parallel first second) =
    electionOriginalExecutableGlueState false (electionSPExecutableNetworkState first) (electionSPExecutableNetworkState second) := by sorry
theorem publication_final_network_state_series (first second : ElectionSPNetworkExpression) : electionSPExecutableNetworkState (.series first second) =
    electionOriginalExecutableGlueState true (electionSPExecutableNetworkState first) (electionSPExecutableNetworkState second) := by sorry
theorem publication_final_network_state_add (forward backward : Bool) (body : ElectionSPNetworkExpression) : electionSPExecutableNetworkState (.add forward backward body) =
    electionOriginalExecutablePoleClosureMap forward backward (electionSPExecutableNetworkState body) := by sorry
theorem publication_final_network_state_exchange (body : ElectionSPNetworkExpression) : electionSPExecutableNetworkState (.exchange body) = electionOriginalExecutablePoleSwap
    (electionSPExecutableNetworkState body) := by sorry
theorem publication_final_network_interior_unit : ElectionSPNetworkInterior .unit = Fin 0 := by sorry
theorem publication_final_network_interior_edge (state : Fin 3) : ElectionSPNetworkInterior (.edge state) = Fin 0 := by sorry
theorem publication_final_network_interior_parallel (first second : ElectionSPNetworkExpression) : ElectionSPNetworkInterior (.parallel first second) = Sum
    (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second) := by sorry
theorem publication_final_network_interior_series (first second : ElectionSPNetworkExpression) : ElectionSPNetworkInterior (.series first second) = Sum (Fin 1) (Sum
    (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second)) := by sorry
theorem publication_final_network_interior_add (forward backward : Bool) (body : ElectionSPNetworkExpression) : ElectionSPNetworkInterior (.add forward backward body) =
    ElectionSPNetworkInterior body := by sorry
theorem publication_final_network_interior_exchange (body : ElectionSPNetworkExpression) : ElectionSPNetworkInterior (.exchange body) = ElectionSPNetworkInterior body := by sorry
theorem publication_final_network_graph_unit : electionSPNetworkGraph .unit = (fun first second => electionSPSeedBoolRelation none first second=true) := by sorry
theorem publication_final_network_graph_edge (state : Fin 3) : electionSPNetworkGraph (.edge state) = (fun first second => electionSPSeedBoolRelation (some state) first
    second=true) := by sorry
theorem publication_final_network_graph_parallel (first second : ElectionSPNetworkExpression) : electionSPNetworkGraph (.parallel first second) = electionMSOParallelUnion 2
    (electionSPNetworkGraph first) (electionSPNetworkGraph second) := by sorry
theorem publication_final_network_graph_series (first second : ElectionSPNetworkExpression) : electionSPNetworkGraph (.series first second) = transportedRelation
    (electionSPSeriesNormalization (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second)) (electionMSOSeriesUnion (electionSPNetworkGraph first)
    (electionSPNetworkGraph second)) := by sorry
theorem publication_final_network_graph_add (forward backward : Bool) (body : ElectionSPNetworkExpression) : electionSPNetworkGraph (.add forward backward body) =
    electionOriginalPoleClosure (electionSPNetworkGraph body) (.inl 0) (.inl 1) forward backward := by sorry
theorem publication_final_network_graph_exchange (body : ElectionSPNetworkExpression) : electionSPNetworkGraph (.exchange body) = transportedRelation (electionSPPoleSwapLabels
    (ElectionSPNetworkInterior body)) (electionSPNetworkGraph body) := by sorry
theorem publication_final_glue_role_left (series : Bool) (role : Fin 5) : electionMSOGlueRoleLeft series role = if role.val=3 then none else if series=true then some (if role.val=0
    then 0 else 1) else some (if role.val=1 then 1 else 0) := by sorry
theorem publication_final_pole_atomic_map (mobile sets : Nat) (forward backward : Bool) (code : ElectionMSOAtomicBits 2 mobile sets) : electionMSOExecutablePoleAtomicMap mobile
    sets forward backward code = (code.1,(fun first second => decide (code.2.1 first second=true ∨ (forward=true ∧ code.1 first (electionMSOPoleIndex mobile 2 0)=true ∧ code.1
    second (electionMSOPoleIndex mobile 2 1)=true) ∨ (backward=true ∧ code.1 first (electionMSOPoleIndex mobile 2 1)=true ∧ code.1 second (electionMSOPoleIndex mobile 2
    0)=true))),code.2.2) := by sorry
section
variable {L R : Type}
theorem publication_final_mso_left_pole (pole : Fin 2) : @electionMSOSeriesLeftEmbedding L R (.inl pole) = if pole.val=0 then .inl 0 else .inl 1 := by sorry
theorem publication_final_mso_left_value (value : L) : @electionMSOSeriesLeftEmbedding L R (.inr value) = .inr (.inl value) := by sorry
theorem publication_final_mso_right_pole (pole : Fin 2) : @electionMSOSeriesRightEmbedding L R (.inl pole) = if pole.val=0 then .inl 1 else .inl 2 := by sorry
theorem publication_final_mso_right_value (value : R) : @electionMSOSeriesRightEmbedding L R (.inr value) = .inr (.inr value) := by sorry
end
section
variable {U : Type}
theorem publication_final_canonical_first_pole (frame : ElectionSPCanonicalNodeFrame U) (C : Quotient frame.partition) (pole : Fin 2) : electionSPCanonicalFirstEmbedding frame C
    (.inl pole) = if pole.val=0 then .inl 0 else .inr (frame.joint C) := by sorry
theorem publication_final_canonical_first_value (frame : ElectionSPCanonicalNodeFrame U) (C : Quotient frame.partition) (value : ElectionSPCanonicalFirstInterior frame C) :
    electionSPCanonicalFirstEmbedding frame C (.inr value) = .inr value.val := by sorry
theorem publication_final_canonical_second_pole (frame : ElectionSPCanonicalNodeFrame U) (C : Quotient frame.partition) (pole : Fin 2) : electionSPCanonicalSecondEmbedding frame C
    (.inl pole) = if pole.val=0 then .inr (frame.joint C) else .inl 1 := by sorry
theorem publication_final_canonical_second_value (frame : ElectionSPCanonicalNodeFrame U) (C : Quotient frame.partition) (value : ElectionSPCanonicalSecondInterior frame C) :
    electionSPCanonicalSecondEmbedding frame C (.inr value) = .inr value.val := by sorry
theorem publication_final_spine_first_pole (frame : ElectionSPSeriesSpineFrame U) (pole : Fin 2) : electionSPSeriesSpineFirstEmbedding frame (.inl pole) = if pole.val=0 then .inl 0
    else .inr frame.joint := by sorry
theorem publication_final_spine_first_value (frame : ElectionSPSeriesSpineFrame U) (value : ElectionSPSeriesSpinePrefixInterior frame) : electionSPSeriesSpineFirstEmbedding frame
    (.inr value) = .inr value.val := by sorry
theorem publication_final_spine_last_pole (frame : ElectionSPSeriesSpineFrame U) (pole : Fin 2) : electionSPSeriesSpineLastEmbedding frame (.inl pole) = if pole.val=0 then .inr
    frame.joint else .inl 1 := by sorry
theorem publication_final_spine_last_value (frame : ElectionSPSeriesSpineFrame U) (value : ElectionSPSeriesSpineFinalInterior frame) : electionSPSeriesSpineLastEmbedding frame
    (.inr value) = .inr value.val := by sorry
theorem publication_final_physical_first_pole {joint : U} (data : ElectionPhysicalSeriesCutData U joint) (pole : Fin 2) : electionPhysicalSeriesLeftEmbedding data (.inl pole) = if
    pole.val=0 then .inl 0 else .inr joint := by sorry
theorem publication_final_physical_first_value {joint : U} (data : ElectionPhysicalSeriesCutData U joint) (value : ElectionPhysicalSeriesLeftInterior data) :
    electionPhysicalSeriesLeftEmbedding data (.inr value) = .inr value.val := by sorry
theorem publication_final_physical_second_pole {joint : U} (data : ElectionPhysicalSeriesCutData U joint) (pole : Fin 2) : electionPhysicalSeriesRightEmbedding data (.inl pole) =
    if pole.val=0 then .inr joint else .inl 1 := by sorry
theorem publication_final_physical_second_value {joint : U} (data : ElectionPhysicalSeriesCutData U joint) (value : ElectionPhysicalSeriesRightInterior data) :
    electionPhysicalSeriesRightEmbedding data (.inr value) = .inr value.val := by sorry
end
theorem publication_final_executable_seed (state : Option (Fin 3)) : electionSPExecutableSeedState state = electionMSOExecutableTypeCode 2 8 8 (electionMSOEffectiveSum
    (electionMSOEffectiveFin 2) (electionMSOEffectiveFin 0)) 8 (electionSPSeedBoolRelation state) (@electionMSOActualPoleValues (Sum (Fin 2) (Fin 0)) (Sum.inl 0) (Sum.inl 1)) (fun
    _ _ => false) := by sorry
theorem publication_final_generated_seeds : electionSPGeneratedSeeds = [electionSPExecutableSeedState none,electionSPExecutableSeedState (some 0), electionSPExecutableSeedState
    (some 1),electionSPExecutableSeedState (some 2)] := by sorry
section
variable {A : Type}
theorem publication_final_pole_swap_pole (pole : Fin 2) : @electionSPPoleSwapCoordinate A (Sum.inl pole) = if pole.val=0 then Sum.inl 1 else Sum.inl 0 := by sorry
theorem publication_final_pole_swap_value (value : A) : electionSPPoleSwapCoordinate (Sum.inr value) = Sum.inr value := by sorry
end
section
variable {U W : Type}
theorem publication_final_spine_action_false (spine : ElectionSPPhysicalSeriesSpine U) (labels : LabelIso U W) : electionSPPhysicalSpineAction false spine labels =
    electionSPPhysicalSeriesSpineRelabel spine labels := by sorry
theorem publication_final_spine_action_true (spine : ElectionSPPhysicalSeriesSpine U) (labels : LabelIso U W) : electionSPPhysicalSpineAction true spine labels =
    electionSPPhysicalSeriesSpineRelabel (electionSPPhysicalSpineReverse spine) labels := by sorry
end
theorem publication_final_gamma_index_bounds (n : Nat) : 0 < n+2 ∧ ∀ i : Fin (n+1), i.val+1 < n+2 := by sorry
theorem publication_final_gamma_native_word {n : Nat} (codes : Fin (n+2) → ElectionSPFiniteNetworkState) (positive : 0 < n+2) (step : ∀ i : Fin (n+1), i.val+1 < n+2) :
    electionRMTCompleteWordGammaNativeWordResult codes = (electionSPNativeSeriesWord ((List.finRange (n+1)).map (fun i => (codes ⟨i.val+1,step i⟩).val))).map (fun inner =>
    electionOriginalExecutableGlueState false inner (codes ⟨0,positive⟩).val) := by sorry
theorem publication_final_residual_query_rap (tag : Nat) (series promoteA promoteB survival : Bool) : ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB
    survival .rap = (tag=2 ∧ promoteA=false ∧ series=false ∧ survival=false) := by sorry
theorem publication_final_residual_query_ras0 (tag : Nat) (series promoteA promoteB survival : Bool) : ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB
    survival .ras0 = (tag=2 ∧ promoteA=false ∧ series=true ∧ survival=false) := by sorry
theorem publication_final_residual_query_ras1 (tag : Nat) (series promoteA promoteB survival : Bool) : ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB
    survival .ras1 = (tag=2 ∧ promoteA=false ∧ series=true ∧ survival=true) := by sorry
theorem publication_final_residual_query_ra1 (tag : Nat) (series promoteA promoteB survival : Bool) : ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB
    survival .ra1 = (tag=2 ∧ promoteA=true) := by sorry
theorem publication_final_residual_query_rbp (tag : Nat) (series promoteA promoteB survival : Bool) : ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB
    survival .rbp = (tag=4 ∧ promoteB=false ∧ series=false ∧ survival=false) := by sorry
theorem publication_final_residual_query_rbs0 (tag : Nat) (series promoteA promoteB survival : Bool) : ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB
    survival .rbs0 = (tag=4 ∧ promoteB=false ∧ series=true ∧ survival=false) := by sorry
theorem publication_final_residual_query_rbs1 (tag : Nat) (series promoteA promoteB survival : Bool) : ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB
    survival .rbs1 = (tag=4 ∧ promoteB=false ∧ series=true ∧ survival=true) := by sorry
theorem publication_final_residual_query_rb1 (tag : Nat) (series promoteA promoteB survival : Bool) : ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB
    survival .rb1 = (tag=4 ∧ promoteB=true) := by sorry
theorem publication_final_residual_query_c (tag : Nat) (series promoteA promoteB survival : Bool) : ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB survival
    .c = (tag=10) := by sorry
theorem publication_final_residual_query_d (tag : Nat) (series promoteA promoteB survival : Bool) : ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB survival
    .d = (tag=12) := by sorry
theorem publication_final_residual_query_e (tag : Nat) (series promoteA promoteB survival : Bool) : ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB survival
    .e = (tag=14) := by sorry
section
variable {V : Type}
theorem publication_final_bare_prefix_none_none (mode : Fin 3) (network : V → V → Prop) (first : V) : electionOriginalBareEdgePrefix mode network first none none = False := by
    sorry
theorem publication_final_bare_prefix_none_some (mode : Fin 3) (network : V → V → Prop) (first v : V) : electionOriginalBareEdgePrefix mode network first none (some v) = (v=first ∧
    (mode.val=0 ∨ mode.val=2)) := by sorry
theorem publication_final_bare_prefix_some_none (mode : Fin 3) (network : V → V → Prop) (first v : V) : electionOriginalBareEdgePrefix mode network first (some v) none = (v=first ∧
    (mode.val=1 ∨ mode.val=2)) := by sorry
theorem publication_final_bare_prefix_some_some (mode : Fin 3) (network : V → V → Prop) (first a b : V) : electionOriginalBareEdgePrefix mode network first (some a) (some b) =
    network a b := by sorry
theorem publication_final_parallel_poles (forward backward : Bool) (a b : Fin 2) : @electionPhysicalParallelPoleArcs V forward backward (.inl a) (.inl b) = ((a=0 ∧ b=1 ∧
    forward=true) ∨ (a=1 ∧ b=0 ∧ backward=true)) := by sorry
theorem publication_final_parallel_pole_value (forward backward : Bool) (a : Fin 2) (b : V) : electionPhysicalParallelPoleArcs forward backward (.inl a) (.inr b) = False := by
    sorry
theorem publication_final_parallel_value_pole (forward backward : Bool) (a : V) (b : Fin 2) : electionPhysicalParallelPoleArcs forward backward (.inr a) (.inl b) = False := by
    sorry
theorem publication_final_parallel_values (forward backward : Bool) (a b : V) : electionPhysicalParallelPoleArcs forward backward (.inr a) (.inr b) = False := by sorry
end
theorem publication_final_rooted_body_series (residual : ElectionOriginalElevenResidual) (profile : NumericCycleProfile) : electionNetworkOriginalRootedBodySourceCount (.series
    residual) profile = electionOriginalNumericSResidualSourceEvaluator residual profile := by sorry
theorem publication_final_rooted_body_d (profile : NumericCycleProfile) : electionNetworkOriginalRootedBodySourceCount .dAssembly profile = electionOriginalNumericDAssemblyCount
    profile := by sorry
theorem publication_final_rooted_body_pointed_sd (profile : NumericCycleProfile) : electionNetworkOriginalRootedBodySourceCount .pointedSD profile =
    electionOriginalNumericPointedSDSourceCount profile := by sorry
theorem publication_final_rooted_body_pointed_d (profile : NumericCycleProfile) : electionNetworkOriginalRootedBodySourceCount .pointedD profile =
    electionOriginalNumericPointedDAssemblyCount profile := by sorry
theorem publication_final_flat_strong_zero : FlatStrongNumber 0 = 0 := by sorry
theorem publication_final_flat_strong_succ (n : Nat) : FlatStrongNumber (n+1) = finiteCardinality ⟨flatStrongGraphListing (optionVertexListing (finListing n)) none⟩ := by sorry
section
variable {U : Type}
theorem publication_final_canonical_frame_partition (data : ElectionSPCanonicalNodeData U) : (electionSPCanonicalNodeFrame data).partition = data.parallel.partition := by sorry
theorem publication_final_canonical_frame_forward (data : ElectionSPCanonicalNodeData U) : (electionSPCanonicalNodeFrame data).forward = data.parallel.forward := by sorry
theorem publication_final_canonical_frame_backward (data : ElectionSPCanonicalNodeData U) : (electionSPCanonicalNodeFrame data).backward = data.parallel.backward := by sorry
theorem publication_final_canonical_frame_joint (data : ElectionSPCanonicalNodeData U) (C : Quotient data.parallel.partition) : ((electionSPCanonicalNodeFrame data).joint C).val =
    (data.split C).fst.val := by sorry
theorem publication_final_canonical_frame_left (data : ElectionSPCanonicalNodeData U) (C : Quotient data.parallel.partition) (v : Sum (Fin 2) (PartitionBlock
    data.parallel.partition C)) : (electionSPCanonicalNodeFrame data).left C v = (data.split C).snd.left v := by sorry
theorem publication_final_rotate_outer_joint (first : ElectionSPSeriesSpineFrame U) (second : ElectionSPSeriesSpineFrame (ElectionSPSeriesSpineFinalInterior first)) :
    (electionSPSeriesRotateOuter first second).joint = second.joint.val := by sorry
theorem publication_final_rotate_outer_left (first : ElectionSPSeriesSpineFrame U) (second : ElectionSPSeriesSpineFrame (ElectionSPSeriesSpineFinalInterior first)) (v : Sum (Fin 2)
    U) : (electionSPSeriesRotateOuter first second).left v = (first.left v ∨ v=Sum.inr first.joint ∨ ∃ x : ElectionSPSeriesSpineFinalInterior first, v=Sum.inr x.val ∧ second.left
    (Sum.inr x)) := by sorry
theorem publication_final_rotate_inner_joint (first : ElectionSPSeriesSpineFrame U) (second : ElectionSPSeriesSpineFrame (ElectionSPSeriesSpineFinalInterior first)) :
    (electionSPSeriesRotateInner first second).joint.val = first.joint := by sorry
theorem publication_final_rotate_inner_left_pole (first : ElectionSPSeriesSpineFrame U) (second : ElectionSPSeriesSpineFrame (ElectionSPSeriesSpineFinalInterior first)) (pole : Fin
    2) : (electionSPSeriesRotateInner first second).left (Sum.inl pole) = (pole=0) := by sorry
theorem publication_final_rotate_inner_left_value (first : ElectionSPSeriesSpineFrame U) (second : ElectionSPSeriesSpineFrame (ElectionSPSeriesSpineFinalInterior first)) (value :
    ElectionSPSeriesSpinePrefixInterior (electionSPSeriesRotateOuter first second)) : (electionSPSeriesRotateInner first second).left (Sum.inr value) = first.left (Sum.inr
    value.val) := by sorry
theorem publication_final_reverse_frame_joint (frame : ElectionSPSeriesSpineFrame U) : (electionSPSeriesReverseFrame frame).joint = frame.joint := by sorry
theorem publication_final_reverse_frame_left_pole (frame : ElectionSPSeriesSpineFrame U) (pole : Fin 2) : (electionSPSeriesReverseFrame frame).left (Sum.inl pole) = (pole=0) := by
    sorry
theorem publication_final_reverse_frame_left_value (frame : ElectionSPSeriesSpineFrame U) (value : U) : (electionSPSeriesReverseFrame frame).left (Sum.inr value) =
    (value≠frame.joint ∧ ¬frame.left (Sum.inr value)) := by sorry
end
theorem publication_final_series_normalization_pole_zero (L R : Type) : (electionSPSeriesNormalization L R).forward (Sum.inl 0) = Sum.inl 0 := by sorry
theorem publication_final_series_normalization_pole_one (L R : Type) : (electionSPSeriesNormalization L R).forward (Sum.inl 1) = Sum.inr (Sum.inl 0) := by sorry
theorem publication_final_series_normalization_pole_two (L R : Type) : (electionSPSeriesNormalization L R).forward (Sum.inl 2) = Sum.inl 1 := by sorry
theorem publication_final_series_normalization_left (L R : Type) (value : L) : (electionSPSeriesNormalization L R).forward (Sum.inr (Sum.inl value)) = Sum.inr (Sum.inr (Sum.inl
    value)) := by sorry
theorem publication_final_series_normalization_right (L R : Type) (value : R) : (electionSPSeriesNormalization L R).forward (Sum.inr (Sum.inr value)) = Sum.inr (Sum.inr (Sum.inr
    value)) := by sorry
section
variable {V : Type u}
theorem publication_final_frame_portal_allocation (vertices : FiniteListing V) (h x : V) (groups : List Nat) (frame : FlatMarkedLabelFrame vertices h x groups) (v : V) :
    (flatMarkedFrameToPortalAllocation vertices h x groups frame).val.tag v = flatMarkedFrameRootTag frame v := by sorry
end
section
variable {C : Type u}
theorem publication_final_singleton_relation_none_none (point : C) : singletonReturnRelation point none none = False := by sorry
theorem publication_final_singleton_relation_none_some (point a : C) : singletonReturnRelation point none (some a) = (a=point) := by sorry
theorem publication_final_singleton_relation_some_none (point a : C) : singletonReturnRelation point (some a) none = True := by sorry
theorem publication_final_singleton_relation_some_some (point a b : C) : singletonReturnRelation point (some a) (some b) = False := by sorry
theorem publication_final_lift_region_none (P : C → Prop) : liftRegion P none = False := by sorry
theorem publication_final_lift_region_some (P : C → Prop) (a : C) : liftRegion P (some a) = P a := by sorry
end
section
variable {V : Type u} {Q : Type v}
theorem publication_final_singleton_return_graph (vertices : FiniteListing V) {label : V → Q} {entry : Q → V} (entryIn : ∀ q, label (entry q)=q) (q : Q) (singleton : ∀ a, label a=q
    → a=entry q) : (singletonReturn vertices entryIn q singleton).graph.val = singletonReturnRelation ⟨entry q,entryIn q⟩ := by sorry
theorem publication_final_one_child_returns_child (vertices : FiniteListing V) {label : V → Q} {entry : Q → V} (entryIn : ∀ q, label (entry q)=q) (child : Q) (singleton : ∀ q,
    q≠child → ∀ a, label a=q → a=entry q) (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩) : selfcoreIndependentOneChildReturns
    vertices entryIn child singleton childGraph child = childGraph := by sorry
theorem publication_final_one_child_returns_other (vertices : FiniteListing V) {label : V → Q} {entry : Q → V} (entryIn : ∀ q, label (entry q)=q) (child : Q) (singleton : ∀ q,
    q≠child → ∀ a, label a=q → a=entry q) (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩) (q : Q) (different : q≠child) :
    (selfcoreIndependentOneChildReturns vertices entryIn child singleton childGraph q).graph.val = singletonReturnRelation ⟨entry q,entryIn q⟩ := by sorry
theorem publication_final_one_child_frame_returns (vertices : FiniteListing V) {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} (entryIn : ∀ q, label (entry q)=q) (ret :
    Option Q) (child : Q) (singleton : ∀ q, q≠child → ∀ a, label a=q → a=entry q) (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn
    child⟩) (above : V → Prop) (eligible : ∀ a : SelfcoreTowerCell label child, above a.val → childGraph.graph.val (some a) none) (guard : levelActualReturnShot outer ret
    child=true ↔ ∃ a : SelfcoreTowerCell label child, above a.val) (q : Q) : (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible
    guard).returns q = selfcoreIndependentOneChildReturns vertices entryIn child singleton childGraph q := by sorry
theorem publication_final_one_child_frame_above (vertices : FiniteListing V) {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} (entryIn : ∀ q, label (entry q)=q) (ret : Option
    Q) (child : Q) (singleton : ∀ q, q≠child → ∀ a, label a=q → a=entry q) (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (above : V → Prop) (eligible : ∀ a : SelfcoreTowerCell label child, above a.val → childGraph.graph.val (some a) none) (guard : levelActualReturnShot outer ret child=true ↔ ∃ a
    : SelfcoreTowerCell label child, above a.val) (q : Q) (a : SelfcoreTowerCell label q) : (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above
    eligible guard).above q a = if q=child then above a.val else ∃ r, ret=some r ∧ outer q r := by sorry
end
section
variable {V : Type u}
theorem publication_final_allocation_shell_cone (tag : V → Option Nat) (c : FlatMarkedAllocationCone tag) : (flatMarkedAllocationShellLabels tag).forward (.inl c) = c.val := by
    sorry
theorem publication_final_allocation_shell_limbo (tag : V → Option Nat) (l : FlatMarkedAllocationLimbo tag) : (flatMarkedAllocationShellLabels tag).forward (.inr (.inl l)) = l.val
    := by sorry
theorem publication_final_allocation_shell_core (tag : V → Option Nat) (p : FlatMarkedAllocationCore tag) : (flatMarkedAllocationShellLabels tag).forward (.inr (.inr p)) = p.val :=
    by sorry
end
theorem publication_final_sigma_fiberwise_forward {A : Type u} (first second : A → Type z) (labels : ∀ a, LabelIso (first a) (second a)) (data : Sigma first) :
    (sigmaFiberwiseLabels first second labels).forward data = ⟨data.fst, (labels data.fst).forward data.snd⟩ := by sorry
abbrev publicationCyclicPosition {slots length : Nat} [positive : NeZero (length+1)]
    {sizes : Fin (slots+1) → Nat} (slot_bound : 0 < slots+1) (assignment : CyclicOrbitAssignment length sizes) :
    OrbitCycleVertex length sizes → Fin (length+1) :=
  @Subtype.val (OrbitCycleVertex length sizes → Fin (length+1))
    (fun position => (∀ v, position ((orbitCyclePermutation length sizes).forward v) = position v + 1) ∧
      position (orbitCycleOrigin length sizes ⟨0,slot_bound⟩) = 0) assignment
theorem publication_final_assignment_chart_forward {slots length : Nat} [positive : NeZero (length+1)] {sizes : Fin (slots+1) → Nat} (slot_bound : 0 < slots+1) (length_bound : 0 <
    length+1) (assignment : CyclicOrbitAssignment length sizes) (k : Fin (length+1)) (v : AssignmentZeroRegion assignment) : @Subtype.val (OrbitCycleVertex length sizes) (fun x =>
    publicationCyclicPosition slot_bound assignment x = k) ((assignmentRegionChart assignment k).forward v) = ((orbitCyclePermutation length sizes).power k.val).forward
    (@Subtype.val (OrbitCycleVertex length sizes) (fun x => publicationCyclicPosition slot_bound assignment x = ⟨0,length_bound⟩) v) := by sorry
theorem publication_final_cyclic_family_from_sequence {slots length : Nat} {sizes : Fin (slots+1) → Nat} [positive : NeZero (length+1)] (assignment : CyclicOrbitAssignment length
    sizes) (loops : Bool) (sequence : CyclicStrongSequence (assignmentReturnPermutation assignment) loops (length+1) (Nat.zero_lt_succ length)) (k : Fin (length+1)) : (@Subtype.val
    ((k : Fin (length+1)) → StrongSetAtom (AssignmentRegion assignment k) loops) (fun atoms => ∀ k, strongSetTransportAtom (assignmentRegionStep assignment k) (atoms k) = atoms
    (k+1)) (cyclicAssignedStrongFromSequence assignment loops sequence)) k = strongSetTransportAtom (assignmentRegionChart assignment k) (sequence.val k) := by sorry
theorem publication_final_cyclic_family_to_sequence {slots length : Nat} {sizes : Fin (slots+1) → Nat} [positive : NeZero (length+1)] (assignment : CyclicOrbitAssignment length
    sizes) (loops : Bool) (family : CyclicAssignedStrongFamily assignment loops) (k : Fin (length+1)) : (cyclicAssignedStrongToSequence assignment loops family).val k =
    strongSetTransportAtom (assignmentRegionChart assignment k).symm ((@Subtype.val ((k : Fin (length+1)) → StrongSetAtom (AssignmentRegion assignment k) loops) (fun atoms => ∀ k,
    strongSetTransportAtom (assignmentRegionStep assignment k) (atoms k) = atoms (k+1)) family) k) := by sorry
theorem publication_final_pair_first_orbit {R : Type} (action : LabelIso R R) (pair : R × R) : electionT2RootedPairFirstOrbit action (permutationOrbitOf (action.product action)
    pair) = permutationOrbitOf action pair.fst := by sorry
theorem publication_final_boundary_index_forward (n : Nat) (phase : Fin (n+2) × Bool) (positive : 0 < n+2) (i : Fin (n+2)) : (electionRMTBoundaryCompensatedIndexLabels n
    phase).forward i = (electionRMTBoundaryIndexPhaseLabels (n+2) positive (electionRMTPhysicalDihedralPhaseInverse phase)).forward i := by sorry
theorem publication_final_natural_owner_index_forward (n power : Nat) (sign : Bool) (positive : 0 < n+2) (i : Fin (n+2)) : (electionRMTNaturalOwnerIndexLabels n power sign).forward
    i = ((if sign then (electionSPFlatPositionAction true (n+2)).trans (cyclicPermutation (n+2) positive) else LabelIso.identity _).trans ((cyclicPermutation (n+2) positive).power
    power)).forward i := by sorry
theorem publication_final_open_histogram_false {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :
    electionRMTOpenGammaDegreeNumericHistogram vertices permutation false degree state = electionRMTOpenOrdinaryDegreeNumericHistogram vertices permutation degree state := by sorry
theorem publication_final_open_histogram_true {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :
    electionRMTOpenGammaDegreeNumericHistogram vertices permutation true degree state = electionRMTOpenReversingDegreeNumericHistogram vertices permutation degree state := by sorry
theorem publication_final_physical_core_numeric_coordinates_nil (row : List Nat) : physicalCoreNumericCellCoordinates row [] = [] := by sorry
theorem publication_final_physical_core_numeric_coordinates_none (row : List Nat) (degree : Nat) (rest : List (Option Nat × Nat)) : physicalCoreNumericCellCoordinates row
    ((none,degree)::rest) = (1,degree)::physicalCoreNumericCellCoordinates row rest := by sorry
theorem publication_final_physical_core_numeric_coordinates_some (row : List Nat) (i degree : Nat) (rest : List (Option Nat × Nat)) : physicalCoreNumericCellCoordinates row ((some
    i,degree)::rest) = (1+row.getD i 0,degree)::physicalCoreNumericCellCoordinates row rest := by sorry
theorem publication_final_label_groups_nil (c : Nat) : flatMarkedLabelGroups [] c = [c-1] := by sorry
theorem publication_final_label_groups_cons (k g c : Nat) (rest : List (Nat × Nat)) : flatMarkedLabelGroups ((k,g)::rest) c = [k,g] ++ rest.flatMap (fun pair => [1,pair.1,pair.2])
    ++ [c-1] := by sorry
theorem publication_final_core_return_groups_nil (c : Nat) : flatMarkedCoreReturnLabelGroups [] c = [c-2] := by sorry
theorem publication_final_core_return_groups_cons (k g c : Nat) (rest : List (Nat × Nat)) : flatMarkedCoreReturnLabelGroups ((k,g)::rest) c = [k,g] ++ rest.flatMap (fun pair =>
    [1,pair.1,pair.2]) ++ [c-2] := by sorry
theorem publication_final_shape_tails_zero : flatMarkedShapeTails 0 = [] := by sorry
theorem publication_final_shape_tails_succ (rem : Nat) : flatMarkedShapeTails (rem+1) = ([],rem+1) :: ((List.range rem).flatMap (fun k => (List.range (rem-k)).flatMap (fun g =>
    (flatMarkedShapeTails (rem-k-g)).map (fun shape => ((k,g)::shape.1,shape.2))))) := by sorry
section
theorem publication_final_unrestricted_column_bound {U I : Type} (vertices : FiniteListing U) (source : LabelIso U U) (slots : LabelIso I I) (matrix :
    ElectionSPActualOwnerHistogramMatrix vertices source slots) (color : PermutationOrbit slots) (period : Nat) (positive : 0 < period) :
    (electionRMTUnrestrictedOwnerHistogramColumnProfile vertices source slots matrix color period positive).bound = vertices.elements.length := by sorry
theorem publication_final_unrestricted_column_multiplicity {U I : Type} (vertices : FiniteListing U) (source : LabelIso U U) (slots : LabelIso I I) (matrix :
    ElectionSPActualOwnerHistogramMatrix vertices source slots) (color : PermutationOrbit slots) (period : Nat) (positive : 0 < period) (q : Nat) :
    (electionRMTUnrestrictedOwnerHistogramColumnProfile vertices source slots matrix color period positive).multiplicity q = if within : period*q ≤ vertices.elements.length then
    (matrix ⟨period*q, Nat.lt_succ_of_le within⟩ color).val else 0 := by sorry
theorem publication_final_tail_counter_stock (word : List (Nat × List Nat)) : electionT2EqSourceTailCounterStock word = (electionT2SourcePayloadCounterKeyListing (finListing
    word.length) (fun i => word[i.val]'i.isLt)).elements.map (fun key => (key.val, word.count key.val)) := by sorry
theorem publication_final_marked_single_source_zero (d l e : Nat) (s : Bool) (o : Nat) (q : Bool) : MarkedSingleSourceNumber 0 d l e s o q = 0 := by sorry
theorem publication_final_marked_single_source_one (d l e : Nat) (s : Bool) (o : Nat) (q : Bool) : MarkedSingleSourceNumber 1 d l e s o q = 0 := by sorry
theorem publication_final_marked_single_source_succ (n d l e : Nat) (s : Bool) (o : Nat) (q : Bool) : MarkedSingleSourceNumber (n+2) d l e s o q = MarkedSingleSourceCount
    (optionListing (finListing n)) none d l e s o q := by sorry
end
section
variable {V : Type u}
theorem publication_final_independent_tail_allocation (vertices : FiniteListing V) (h : V) (k g : Nat) (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: k
    :: g :: groups)) (p : FlatMarkedAllocationCore allocation.tag) : (flatMarkedIndependentFrameTailAllocation vertices h k g groups allocation).tag p = flatMarkedAllocationCoreTag
    allocation.tag p := by sorry
theorem publication_final_root_allocation_label_code (vertices : FiniteListing V) (h x : V) (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) (a : SelfcoreChainOrdinary h x) : (flatMarkedRootAllocationToLabelCode vertices h x groups allocation firstPortal).val a
    = flatMarkedAllocationOrdinaryTag vertices h x groups allocation firstPortal a := by sorry
end
section
variable {V : Type u}
theorem publication_final_label_code_frame_owner (vertices : FiniteListing V) {h m : V} (different : m ≠ h) (groups : List Nat) (code : FlatMarkedLabelCode vertices h m groups) (v
    : V) : (flatMarkedLabelCodeToFrame vertices different groups code).owner v = if root : v = h then .inl false else if mark : v = m then .inl true else .inr (code.val ⟨v, root,
    mark⟩) := by sorry
theorem publication_final_label_frame_code_tag (vertices : FiniteListing V) {h m : V} {groups : List Nat} (frame : FlatMarkedLabelFrame vertices h m groups) (a :
    SelfcoreChainOrdinary h m) : (flatMarkedLabelFrameToCode vertices frame).val a = flatMarkedLabelFrameTag vertices frame a := by sorry
theorem publication_final_label_frame_code_forward (vertices : FiniteListing V) {h m : V} (different : m ≠ h) (groups : List Nat) (frame : FlatMarkedLabelFrame vertices h m groups)
    : (flatMarkedLabelFrameCodeLabels vertices different groups).forward frame = flatMarkedLabelFrameToCode vertices frame := by sorry
theorem publication_final_root_allocation_frame (vertices : FiniteListing V) {h x : V} (different : x ≠ h) (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1
    :: groups)) (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) : flatMarkedRootAllocationToFrame vertices different groups allocation firstPortal =
    flatMarkedLabelCodeToFrame vertices different groups (flatMarkedRootAllocationToLabelCode vertices h x groups allocation firstPortal) := by sorry
theorem publication_final_portal_allocation_frame (vertices : FiniteListing V) {h x : V} (different : x ≠ h) (groups : List Nat) (allocation : FlatMarkedPortalAllocation vertices h
    x groups) : flatMarkedPortalAllocationToFrame vertices different groups allocation = flatMarkedRootAllocationToFrame vertices different groups allocation.val
    allocation.property := by sorry
theorem publication_final_portal_frame_forward (vertices : FiniteListing V) {h x : V} (different : x ≠ h) (groups : List Nat) (allocation : FlatMarkedPortalAllocation vertices h x
    groups) : (flatMarkedPortalAllocationFrameLabels vertices different groups).forward allocation = flatMarkedPortalAllocationToFrame vertices different groups allocation := by
    sorry
theorem publication_final_whole_portal_forward_allocation (vertices : FiniteListing V) (h x : V) (k g c : Nat) (rest : List (Nat × Nat)) (code : FlatMarkedWholeMarkedCode vertices
    h x ((k, g) :: rest) c) : ((flatMarkedWholeMarkedPortalCodeLabels vertices h x k g c rest).forward code).fst.val = code.val.fst := by sorry
theorem publication_final_whole_portal_forward_child (vertices : FiniteListing V) (h x : V) (k g c : Nat) (rest : List (Nat × Nat)) (code : FlatMarkedWholeMarkedCode vertices h x
    ((k, g) :: rest) c) : HEq ((flatMarkedWholeMarkedPortalCodeLabels vertices h x k g c rest).forward code).snd code.val.snd := by sorry
end
section
variable {V : Type u}
theorem publication_final_core_presentation_graph {vertices : FiniteListing V} {h : V} {marks : V → Prop} (presentation : PhysicalCoreFamilyPresentation vertices h marks) :
    (physicalCorePresentationGraph presentation).val = (presentation.frame.inflated presentation.cells).relation := by sorry
theorem publication_final_core_presentation_from_code {vertices : FiniteListing V} {h : V} {marks : V → Prop} (code : PhysicalCorePresentationCode vertices h marks) :
    physicalCorePresentationFromCode code = ⟨code.fst, physicalCoreOwnerFrame code.fst code.snd.fst, rfl, rfl, code.snd.snd⟩ := by sorry
theorem publication_final_core_frame_owner {vertices : FiniteListing V} {h : V} {marks : V → Prop} (presentation : PhysicalCoreFamilyPresentation vertices h marks) :
    (physicalCoreFrameOwner presentation).val = presentation.frame.label := by sorry
theorem publication_final_original_core_code_forward (vertices : FiniteListing V) (h : V) (marks : V → Prop) (graph : OriginalMarkedStrongGraph V h marks) :
    (originalMarkedStrongCoreCodeLabels vertices h marks).forward graph = physicalCorePresentationToCode (originalPhysicalCorePresentation vertices h marks graph) := by sorry
theorem publication_final_original_core_fiber_code_forward {vertices : FiniteListing V} {h : V} {marks : V → Prop} (core : PhysicalCoreDescriptor vertices h marks) (graph :
    OriginalMarkedStrongCoreFiber core) : ((originalMarkedStrongCoreFiberCodeLabels core).forward graph).val = (originalMarkedStrongCoreCodeLabels vertices h marks).forward
    graph.val := by sorry
theorem publication_final_physical_core_fiber_forward {vertices : FiniteListing V} {h : V} {marks : V → Prop} (core : PhysicalCoreDescriptor vertices h marks) (code : {code :
    PhysicalCorePresentationCode vertices h marks // code.fst = core}) : (physicalCoreFiberCodeLabels core).forward code = code.property ▸ code.val.snd := by sorry
theorem publication_final_original_core_fiber_labels {vertices : FiniteListing V} {h : V} {marks : V → Prop} (core : PhysicalCoreDescriptor vertices h marks) :
    originalMarkedStrongCoreFiberLabels core = (originalMarkedStrongCoreFiberCodeLabels core).trans (physicalCoreFiberCodeLabels core) := by sorry
theorem publication_final_physical_core_numeric_slots {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) : physicalCoreNumericCellSlots core = (by
      classical
      letI : BEq {q // CanonicalInflatablePosition core.state q} := instBEqOfDecidableEq
      exact core.state.vertices.elements.map (fun q =>
        (if position : CanonicalInflatablePosition core.state q then
          some ((inflationPositionListing core.state).elements.idxOf ⟨q, position⟩) else none,
          graphOutDegree core.state.vertices core.state.relation q))) := by sorry
end
section
variable {U : Type}
theorem publication_final_ordinary_owner_length_tag (vertices : FiniteListing U) (permutation : LabelIso U U) {n : Nat} (joints : ElectionSPOrdinaryFixedJointTuple permutation n)
    (orbit : PermutationOrbit (electionSPOrdinaryRemainingPermutation permutation joints)) : (electionSPOrdinaryOwnerLengthTag vertices permutation joints orbit).val =
    finiteOrbitPeriod (electionSPOrdinaryRemainingListing vertices joints) (electionSPOrdinaryRemainingPermutation permutation joints) orbit := by sorry
theorem publication_final_after_ordinary_bound (vertices : FiniteListing U) (permutation : LabelIso U U) (n : Nat) : (electionSPAfterOrdinaryJointsProfile vertices permutation
    n).bound = vertices.elements.length := by sorry
theorem publication_final_after_ordinary_multiplicity (vertices : FiniteListing U) (permutation : LabelIso U U) (n length : Nat) : (electionSPAfterOrdinaryJointsProfile vertices
    permutation n).multiplicity length = (actualPermutationNumericProfile vertices permutation).multiplicity length - (if length = 1 then n else 0) := by sorry
theorem publication_final_after_reversing_bound (vertices : FiniteListing U) (permutation : LabelIso U U) (n : Nat) : (electionSPAfterReversingJointsProfile vertices permutation
    n).bound = vertices.elements.length := by sorry
theorem publication_final_after_reversing_multiplicity (vertices : FiniteListing U) (permutation : LabelIso U U) (n length : Nat) : (electionSPAfterReversingJointsProfile vertices
    permutation n).multiplicity length = PermutationOrbitInventory vertices permutation length - ((if length = 2 then n/2 else 0) + (if length = 1 then n%2 else 0)) := by sorry
theorem publication_final_ordinary_column_bound (vertices : FiniteListing U) (permutation : LabelIso U U) {n : Nat} (joints : ElectionSPOrdinaryFixedJointTuple permutation n)
    (matrix : ElectionSPOrdinaryOwnerHistogram vertices permutation joints) (realized : ∃ owners, electionSPOrdinaryOwnerLengthHistogram vertices permutation joints owners =
    matrix) (i : Fin (n+1)) : (electionSPOrdinaryHistogramColumnProfile vertices permutation joints matrix realized i).bound = (electionSPOrdinaryRemainingListing vertices
    joints).elements.length := by sorry
theorem publication_final_ordinary_column_multiplicity (vertices : FiniteListing U) (permutation : LabelIso U U) {n : Nat} (joints : ElectionSPOrdinaryFixedJointTuple permutation
    n) (matrix : ElectionSPOrdinaryOwnerHistogram vertices permutation joints) (realized : ∃ owners, electionSPOrdinaryOwnerLengthHistogram vertices permutation joints owners =
    matrix) (i : Fin (n+1)) (length : Nat) : (electionSPOrdinaryHistogramColumnProfile vertices permutation joints matrix realized i).multiplicity length = if within : length ≤
    (electionSPOrdinaryRemainingListing vertices joints).elements.length then (matrix ⟨length, Nat.lt_succ_of_le within⟩ i).val else 0 := by sorry
theorem publication_final_reflected_column_bound (vertices : FiniteListing U) (source : LabelIso U U) (m : Nat) (matrix : ElectionSPActualOwnerHistogramMatrix vertices source
    (electionSPFlatPositionAction true m)) (orbit : PermutationOrbit (electionSPFlatPositionAction true m)) : (electionSPReflectedHistogramColumnProfile vertices source m matrix
    orbit).bound = vertices.elements.length := by sorry
theorem publication_final_reflected_column_multiplicity (vertices : FiniteListing U) (source : LabelIso U U) (m : Nat) (matrix : ElectionSPActualOwnerHistogramMatrix vertices
    source (electionSPFlatPositionAction true m)) (orbit : PermutationOrbit (electionSPFlatPositionAction true m)) (q : Nat) : (electionSPReflectedHistogramColumnProfile vertices
    source m matrix orbit).multiplicity q = if q = 0 then 0 else if within : electionSPReflectedOwnerCyclePeriod m orbit*q ≤ vertices.elements.length then (matrix
    ⟨electionSPReflectedOwnerCyclePeriod m orbit*q, Nat.lt_succ_of_le within⟩ orbit).val else 0 := by sorry
theorem publication_final_nonempty_profile_anchor (profile : NumericCycleProfile) (positive : 0 < numericCycleProfileWeight profile) : (numericCycleProfileVertexListing
    profile).elements[0]? = some (electionSPNumericNonemptyProfileAnchor profile positive) := by sorry
theorem publication_final_ordinary_owner_histogram (vertices : FiniteListing U) (permutation : LabelIso U U) {n : Nat} (joints : ElectionSPOrdinaryFixedJointTuple permutation n)
    (owners : PermutationOrbit (electionSPOrdinaryRemainingPermutation permutation joints) → Fin (n+1)) : electionSPOrdinaryOwnerLengthHistogram vertices permutation joints owners
    = fiberColorPopulationMatrix (electionSPOrdinaryOwnerOrbitListing vertices permutation joints) (electionSPOrdinaryOwnerLengthTag vertices permutation joints) (fun _ => Fin
    (n+1)) owners := by sorry
end
section
variable {V : Type u} {I : Type w}
theorem publication_final_color_population_vector (vertices : FiniteListing V) (tag : V → I) (i : I) : (colorPopulationVector vertices tag i).val = (tagFiberListing vertices tag
    i).elements.length := by sorry
end
section
variable {V : Type u} {C : Type w}
theorem publication_final_fiber_color_population_matrix (vertices : FiniteListing V) (tag : V → C) (cells : C → Type z) (values : ∀ v, cells (tag v)) (c : C) (i : cells c) :
    (fiberColorPopulationMatrix vertices tag cells values c i).val = (colorPopulationVector (tagFiberListing vertices tag c) (splitFiberFunction tag cells values c) i).val := by
    sorry
end
section
theorem publication_final_gamma_parity_zero {I : Type} (slots : LabelIso I I) (exchange : I → Bool) (i : I) : electionRMTGammaPowerPoleParity slots exchange 0 i = false := by sorry
theorem publication_final_gamma_parity_succ {I : Type} (slots : LabelIso I I) (exchange : I → Bool) (n : Nat) (i : I) : electionRMTGammaPowerPoleParity slots exchange (n+1) i =
    Bool.xor (electionRMTGammaPowerPoleParity slots exchange n i) (exchange ((slots.power n).forward i)) := by sorry
end
section
variable {V : Type u}
theorem publication_final_label_identity_forward (x : V) : (LabelIso.identity V).forward x = x := by sorry
theorem publication_final_block_power_forward {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (n : Nat) (C : Quotient partition.val) (v :
    PartitionBlock partition.val C) : ((strongSetBlockPower partition n C).forward v).val = (permutation.power n).forward v.val := by sorry
theorem publication_final_orbit_return_value (vertices : FiniteListing V) {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (orbit :
    StrongSetBlockOrbit partition) : strongSetOrbitReturn vertices partition orbit = (strongSetBlockPower partition (StrongSetBlockCyclePeriod vertices partition orbit)
    (strongSetOrbitBase partition orbit)).trans (fiberEqualityLabels (PartitionBlock partition.val) (finite_orbit_period_exact (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition) orbit).2.1) := by sorry
end
section
variable {I : Type u} (fiber : I → Type z)
theorem publication_final_fiber_equality_forward {a b : I} (same : a = b) (x : fiber a) : (fiberEqualityLabels fiber same).forward x = same ▸ x := by sorry
end
theorem publication_final_label_frame_index_bound (groups : List Nat) (i : Fin groups.length) : i.val < groups.length := by sorry
section
variable {V : Type u}
theorem publication_final_frame_interpreter_nil_code (c : Nat) (vertices : FiniteListing V) (h : V) (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups []
    c)) : (flatMarkedRecursiveFrameInterpreter [] c vertices h allocation).Code = FlatStrongGraph V h := by sorry
theorem publication_final_frame_interpreter_nil_mark (c : Nat) (vertices : FiniteListing V) (h : V) (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups []
    c)) : (flatMarkedRecursiveFrameInterpreter [] c vertices h allocation).mark = h := by sorry
theorem publication_final_frame_interpreter_nil_assemble (c : Nat) (vertices : FiniteListing V) (h : V) (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups
    [] c)) : HEq (fun code : (flatMarkedRecursiveFrameInterpreter [] c vertices h allocation).Code => ((flatMarkedRecursiveFrameInterpreter [] c vertices h allocation).assemble
    code).val) (fun graph : FlatStrongGraph V h => graph.val) := by sorry
theorem publication_final_frame_interpreter_cons_code (k g c : Nat) (rest : List (Nat × Nat))
    (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    (x : V) (firstPortal : ∀ v,allocation.tag v = some 0 ↔ v = x) :
    (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).Code =
      (let remaining := flatMarkedRootLabelGroups rest c
       let cores := subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n+3))
       let child := flatMarkedRecursiveFrameInterpreter rest c cores (flatMarkedFrameEntry allocation)
         (flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation)
       Sigma (fun childCode : child.Code => FlatMarkedShellFactorCode
         (FlatMarkedAllocationCone allocation.tag) (FlatMarkedAllocationLimbo allocation.tag)
         (FlatMarkedCorePool (child.assemble childCode) child.mark) (flatMarkedFramePortal allocation firstPortal))) := by sorry
theorem publication_final_frame_interpreter_cons_mark (k g c : Nat) (rest : List (Nat × Nat)) (vertices : FiniteListing V) (h : V) (allocation : FlatMarkedRootAllocation vertices h
    (flatMarkedRootLabelGroups ((k,g)::rest) c)) (x : V) (firstPortal : ∀ v,allocation.tag v = some 0 ↔ v = x) : (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h
    allocation).mark = x := by sorry
theorem publication_final_frame_interpreter_cons_assemble (k g c : Nat) (rest : List (Nat × Nat))
    (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    (x : V) (firstPortal : ∀ v,allocation.tag v = some 0 ↔ v = x) :
    HEq (fun code : (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).Code =>
      ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code).val)
      (let remaining := flatMarkedRootLabelGroups rest c
       let cores := subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n+3))
       let child := flatMarkedRecursiveFrameInterpreter rest c cores (flatMarkedFrameEntry allocation)
         (flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation)
       fun code : Sigma (fun childCode : child.Code => FlatMarkedShellFactorCode
         (FlatMarkedAllocationCone allocation.tag) (FlatMarkedAllocationLimbo allocation.tag)
         (FlatMarkedCorePool (child.assemble childCode) child.mark) (flatMarkedFramePortal allocation firstPortal)) =>
         flatMarkedPhysicalFrameRelation
           (flatMarkedFactorToFixedShell (child.assemble code.1) (child.valid code.1) code.2).val) := by sorry
theorem publication_final_whole_frame_mark {vertices : FiniteListing V} {h : V} {kg : List (Nat × Nat)} {c : Nat} (code : FlatMarkedWholeFrameCode vertices h kg c) :
    flatMarkedWholeFrameMark code = (flatMarkedRecursiveFrameInterpreter kg c vertices h code.1).mark := by sorry
theorem publication_final_whole_frame_graph {vertices : FiniteListing V} {h : V} {kg : List (Nat × Nat)} {c : Nat} (code : FlatMarkedWholeFrameCode vertices h kg c) :
    flatMarkedWholeFrameGraph code = (flatMarkedRecursiveFrameInterpreter kg c vertices h code.1).assemble code.2 := by sorry
theorem publication_final_physical_frame_graph_value (vertices : FiniteListing V) {h x : V} {k g : Nat} {groups : List Nat} {allocation : FlatMarkedRootAllocation vertices h
    (1::k::g::groups)} {firstPortal : ∀ v,allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag} (data : FlatMarkedPhysicalFrameShell allocation
    firstPortal focus) : (flatMarkedPhysicalFrameGraph vertices data).val = flatMarkedPhysicalFrameRelation data := by sorry
theorem publication_final_whole_code_graph_value (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c) (code : FlatMarkedWholeMarkedCode
    vertices h x kg c) : (flatMarkedWholeCodeToGraph vertices h x kg c positive code).val = flatMarkedWholeFrameGraph code.val := by sorry
theorem publication_final_whole_graph_code_available (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat)) (c : Nat) (graph : FlatMarkedWholeProfileGraph vertices h x kg
    c) : ∃ code : FlatMarkedWholeMarkedCode vertices h x kg c,flatMarkedWholeFrameGraph code.val = graph.val := by sorry
theorem publication_final_whole_graph_code_value (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat)) (c : Nat) (graph : FlatMarkedWholeProfileGraph vertices h x kg c)
    (existsCode : ∃ code : FlatMarkedWholeMarkedCode vertices h x kg c,flatMarkedWholeFrameGraph code.val = graph.val) : flatMarkedWholeGraphToCode vertices h x kg c graph =
    Classical.choose existsCode := by sorry
theorem publication_final_whole_profile_labels_value (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c) (graph :
    FlatMarkedWholeProfileGraph vertices h x kg c) : (flatMarkedWholeProfileCodeLabels vertices h x kg c positive).forward graph = flatMarkedWholeGraphToCode vertices h x kg c
    graph := by sorry
theorem publication_final_manuscript_shell_labels_value (vertices : FiniteListing V) {h x : V} (different : x ≠ h) : flatMarkedManuscriptWholeShellLabels vertices different =
    (flatMarkedWholeShapeGraphLabels vertices different).trans (sigmaFiberwiseLabels _ _ (fun shape => flatMarkedWholeProfileCodeLabels vertices h x shape.val.1 shape.val.2
    shape.property.2.1)) := by sorry
end
section
variable {V : Type u} {vertices : FiniteListing V} {h : V} {marks : V → Prop}
theorem publication_final_core_owner_type (core : PhysicalCoreDescriptor vertices h marks) : PhysicalCoreOwner core = {owner : V → {a // core.survivors a} // (∀ q, owner q.val = q)
    ∧ ∀ q, ¬ CanonicalInflatablePosition core.state q → ∀ a, owner a = q → a = q.val} := by sorry
theorem publication_final_core_owner_frame_vertices (core : PhysicalCoreDescriptor vertices h marks) (owner : PhysicalCoreOwner core) : (physicalCoreOwnerFrame core owner).vertices
    = vertices := by sorry
theorem publication_final_core_owner_frame_label (core : PhysicalCoreDescriptor vertices h marks) (owner : PhysicalCoreOwner core) (a : V) : (physicalCoreOwnerFrame core
    owner).label a = owner.val a := by sorry
theorem publication_final_core_owner_frame_entry (core : PhysicalCoreDescriptor vertices h marks) (owner : PhysicalCoreOwner core) (q : {a // core.survivors a}) :
    (physicalCoreOwnerFrame core owner).entry q = q.val := by sorry
theorem publication_final_core_fiber_type (core : PhysicalCoreDescriptor vertices h marks) : PhysicalCoreFiberCode core = Sigma (fun owner : PhysicalCoreOwner core =>
    SingleEntryInflationData core.state.relation (physicalCoreOwnerFrame core owner).label (physicalCoreOwnerFrame core owner).entry) := by sorry
theorem publication_final_core_presentation_type (vertices : FiniteListing V) (h : V) (marks : V → Prop) : PhysicalCorePresentationCode vertices h marks = Sigma (fun core :
    PhysicalCoreDescriptor vertices h marks => PhysicalCoreFiberCode core) := by sorry
theorem publication_final_core_descriptor_state_value (vertices : FiniteListing V) (h : V)
    (marks survivors : V → Prop) (headerIn : survivors h)
    (graph : StrongRootedGraph {a // survivors a} ⟨h,headerIn⟩) :
    physicalCoreDescriptorState vertices h marks survivors headerIn graph =
      {carrier := {a // survivors a}, vertices := subtypeListing vertices survivors,
       relation := graph.val, header := ⟨h,headerIn⟩, marks := fun a => marks a.val,
       strong := graph.property.1, headerValid := graph.property.2.2} := by sorry
theorem publication_final_core_state_value (core : PhysicalCoreDescriptor vertices h marks) : core.state = physicalCoreDescriptorState vertices h marks core.survivors core.headerIn
    core.graph := by sorry
end
section
theorem publication_final_canonical_clean_core_value (state : MarkedStrongState.{u}) :
    canonicalMarkedCleanCore state =
      {carrier := CanonicalMarkedCoreVertex state,
       vertices := quotientListing state.vertices (canonicalCleanSetoid state),
       relation := canonicalMarkedCoreRelation state,
       header := canonicalMarkedCoreVertex state state.header,
       marks := fun q => ∃ v, state.marks v ∧ canonicalMarkedCoreVertex state v = q,
       strong := canonical_marked_core_strong state,
       headerValid := canonical_marked_core_header_valid state} := by sorry
theorem publication_final_canonical_frame_vertices (state : MarkedStrongState.{u}) : (canonicalOriginalInflationFrame state).vertices = state.vertices := by sorry
theorem publication_final_canonical_frame_label (state : MarkedStrongState.{u}) (a : state.carrier) : (canonicalOriginalInflationFrame state).label a = canonicalMarkedCoreVertex
    state a := by sorry
theorem publication_final_canonical_frame_entry (state : MarkedStrongState.{u}) (q : CanonicalMarkedCoreVertex state) : (canonicalOriginalInflationFrame state).entry q =
    ((canonicalCoreEntryLabels state).forward q).val := by sorry
theorem publication_final_inflation_cell_present (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A) (counts : ColorPopulationVector extras {q //
    CanonicalInflatablePosition core q}) (q : core.carrier) (position : CanonicalInflatablePosition core q) : inflationProfileCellSize core extras counts q = 1 + (counts
    ⟨q,position⟩).val := by sorry
theorem publication_final_inflation_cell_absent (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A) (counts : ColorPopulationVector extras {q //
    CanonicalInflatablePosition core q}) (q : core.carrier) (position : ¬ CanonicalInflatablePosition core q) : inflationProfileCellSize core extras counts q = 1 := by sorry
theorem publication_final_canonical_profile_weight (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A) (counts : ColorPopulationVector extras {q //
    CanonicalInflatablePosition core q}) : canonicalInflationProfileWeight core extras counts = (core.vertices.elements.map (fun q => StrongRootNumber (inflationProfileCellSize
    core extras counts q) * (2 ^ inflationProfileCellSize core extras counts q - 1) ^ graphOutDegree core.vertices core.relation q)).prod := by sorry
end
section
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
theorem publication_final_native_physical_contents_value
    (node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret) :
    markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node =
      ⟨node.fst,node.snd.1,fun q =>
        @Subtype.val
          (MarkedTowerFinitePhysicalCodes fuel (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))))
          (fun code =>
            let physical := markedTowerFinitePhysicalCodesDecode fuel
              (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))) code
            MarkedTowerPhysicalTreeNativeLevels physical (markedTowerFiniteNativeChildMarks frame marks q.val) (some none) ∧
            MarkedTowerPhysicalTreeBodyAdmissible physical ∧ MarkedTowerPhysicalTreeFaithfulReturns physical ∧
            markedTowerPhysicalTreePins physical (some ⟨frame.entry q.val,frame.entryIn q.val⟩)
              (markedTowerFiniteNativeChildMarks frame marks q.val) ∧
            MarkedTowerPhysicalTreeIndependentCoreCells physical (markedTowerFiniteNativeChildMarks frame marks q.val))
          (node.snd.2 q)⟩ := by sorry
end
section
theorem publication_final_cyclic_assignment_type (slots length : Nat) (sizes : Fin (slots+1) → Nat) (slot_bound : 0 < slots+1) : CyclicOrbitAssignment length sizes =
    @OrbitRegionAssignment (OrbitCycleVertex length sizes) (orbitCyclePermutation length sizes) length (orbitCycleOrigin length sizes ⟨0,slot_bound⟩) := by sorry
theorem publication_final_assignment_region_type {slots length : Nat} {sizes : Fin (slots+1) → Nat} (assignment : CyclicOrbitAssignment length sizes) (k : Fin (length+1))
    (slot_bound : 0 < slots+1) : AssignmentRegion assignment k = @OrbitAssignedRegion (OrbitCycleVertex length sizes) (orbitCyclePermutation length sizes) length (orbitCycleOrigin
    length sizes ⟨0,slot_bound⟩) assignment k := by sorry
theorem publication_final_assignment_zero_region_type {slots length : Nat} {sizes : Fin (slots+1) → Nat} (assignment : CyclicOrbitAssignment length sizes) (slot_bound : 0 <
    slots+1) (length_bound : 0 < length+1) : AssignmentZeroRegion assignment = @OrbitAssignedRegion (OrbitCycleVertex length sizes) (orbitCyclePermutation length sizes) length
    (orbitCycleOrigin length sizes ⟨0,slot_bound⟩) assignment ⟨0,length_bound⟩ := by sorry
theorem publication_final_assignment_step_value {slots length : Nat} {sizes : Fin (slots+1) → Nat} (assignment : CyclicOrbitAssignment length sizes) (k : Fin (length+1))
    (slot_bound : 0 < slots+1) : assignmentRegionStep assignment k = @orbitAssignedStep (OrbitCycleVertex length sizes) (orbitCyclePermutation length sizes) length
    (orbitCycleOrigin length sizes ⟨0,slot_bound⟩) assignment k := by sorry
theorem publication_final_assignment_return_value {slots length : Nat} {sizes : Fin (slots+1) → Nat} (assignment : CyclicOrbitAssignment length sizes) (slot_bound : 0 < slots+1) :
    assignmentReturnPermutation assignment = @orbitAssignedReturn (OrbitCycleVertex length sizes) (orbitCyclePermutation length sizes) length (orbitCycleOrigin length sizes
    ⟨0,slot_bound⟩) assignment := by sorry
theorem publication_final_cyclic_strong_family_type {slots length : Nat} {sizes : Fin (slots+1) → Nat} [positive : NeZero (length+1)] (assignment : CyclicOrbitAssignment length
    sizes) (loops : Bool) : CyclicAssignedStrongFamily assignment loops = {atoms : (k : Fin (length+1)) → StrongSetAtom (AssignmentRegion assignment k) loops // ∀ k,
    strongSetTransportAtom (assignmentRegionStep assignment k) (atoms k) = atoms (k+1)} := by sorry
theorem publication_final_cyclic_all_valid_family_type {slots length : Nat} {sizes : Fin (slots+1) → Nat} [positive : NeZero (length+1)] (assignment : CyclicOrbitAssignment length
    sizes) : AllValidCyclicAssignedStrongFamily assignment = {family : CyclicAssignedStrongFamily assignment false // ∀ k, strongAtomAllRootsValid ((@Subtype.val ((k : Fin
    (length+1)) → StrongSetAtom (AssignmentRegion assignment k) false) (fun atoms => ∀ k, strongSetTransportAtom (assignmentRegionStep assignment k) (atoms k) = atoms (k+1))
    family) k)} := by sorry
end
section
variable {V : Type u} {h : V} {tree : RootedParentTree V h}
theorem publication_final_assembled_focus_root (inputs : TreeLocalData tree) : assembledFocus inputs h = none := by sorry
theorem publication_final_assembled_focus_proper (inputs : TreeLocalData tree) (v : V) (different : v ≠ h) : assembledFocus inputs v = Option.map Subtype.val ((inputs.assemblies
    (tree.parent v)).val.fst.val ⟨v,different,rfl⟩) := by sorry
theorem publication_final_assembled_direct_root (inputs : TreeLocalData tree) : assembledDirect inputs h ↔ False := by sorry
theorem publication_final_assembled_direct_proper (inputs : TreeLocalData tree) (v : V) (different : v ≠ h) : assembledDirect inputs v ↔ (inputs.assemblies (tree.parent
    v)).val.snd.val ⟨v,different,rfl⟩ := by sorry
theorem publication_final_assembled_grammar_tree (inputs : TreeLocalData tree) : (assembleTreeGrammar inputs).tree = tree := by sorry
theorem publication_final_assembled_grammar_focus (inputs : TreeLocalData tree) (v : V) : (assembleTreeGrammar inputs).focus v = assembledFocus inputs v := by sorry
theorem publication_final_assembled_grammar_direct (inputs : TreeLocalData tree) (v : V) : (assembleTreeGrammar inputs).direct v ↔ assembledDirect inputs v := by sorry
theorem publication_final_assembled_grammar_escape (inputs : TreeLocalData tree) (v : V) : (assembleTreeGrammar inputs).escape v ↔ inputs.escape v := by sorry
end
/-- The element type of an explicitly supplied finite-population witness. -/
abbrev publicationPopulationCarrier {A : Type u} (_witness : FiniteListing A) : Type u := A
theorem publication_final_population_selfcoreTowerExitTargetListing_complete : ∀ {Q : Type v} (vertices : ReducibleFlow.Formal.FiniteListing Q) (outer : Q → Q → Prop) (ret : Option
    Q) (q : Q) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.selfcoreTowerExitTargetListing vertices outer ret q)), List.Mem input
    (ReducibleFlow.Formal.selfcoreTowerExitTargetListing vertices outer ret q).elements := by sorry
theorem publication_final_population_selfcoreTowerExitTargetListing_nodup : ∀ {Q : Type v} (vertices : ReducibleFlow.Formal.FiniteListing Q) (outer : Q → Q → Prop) (ret : Option Q)
    (q : Q), (ReducibleFlow.Formal.selfcoreTowerExitTargetListing vertices outer ret q).elements.Nodup := by sorry
theorem publication_final_population_selfcoreMHistogramRows_complete : ∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (E : V → V → Prop) (child ret : V) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.selfcoreMHistogramRows vertices E child ret)), List.Mem input
    (ReducibleFlow.Formal.selfcoreMHistogramRows vertices E child ret).elements := by sorry
theorem publication_final_population_selfcoreMHistogramRows_nodup : ∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (E : V → V → Prop) (child ret : V),
    (ReducibleFlow.Formal.selfcoreMHistogramRows vertices E child ret).elements.Nodup := by sorry
theorem publication_final_population_colorPopulationAssignmentListing_complete : ∀ {V : Type u} {I : Type w} (vertices : ReducibleFlow.Formal.FiniteListing V) (classes :
    ReducibleFlow.Formal.FiniteListing I) (reference : V → I) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.colorPopulationAssignmentListing
    vertices classes reference)), List.Mem input (ReducibleFlow.Formal.colorPopulationAssignmentListing vertices classes reference).elements := by sorry
theorem publication_final_population_colorPopulationAssignmentListing_nodup : ∀ {V : Type u} {I : Type w} (vertices : ReducibleFlow.Formal.FiniteListing V) (classes :
    ReducibleFlow.Formal.FiniteListing I) (reference : V → I), (ReducibleFlow.Formal.colorPopulationAssignmentListing vertices classes reference).elements.Nodup := by sorry
theorem publication_final_population_markedTowerFiniteEntryLevelListing_complete : ∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.markedTowerFiniteEntryLevelListing vertices)), List.Mem input
    (ReducibleFlow.Formal.markedTowerFiniteEntryLevelListing vertices).elements := by sorry
theorem publication_final_population_markedTowerFiniteEntryLevelListing_nodup : ∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C),
    (ReducibleFlow.Formal.markedTowerFiniteEntryLevelListing vertices).elements.Nodup := by sorry
theorem publication_final_population_markedTowerFiniteEntryOwnerListing_complete : ∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.markedTowerFiniteEntryOwnerListing vertices)), List.Mem input
    (ReducibleFlow.Formal.markedTowerFiniteEntryOwnerListing vertices).elements := by sorry
theorem publication_final_population_markedTowerFiniteEntryOwnerListing_nodup : ∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C),
    (ReducibleFlow.Formal.markedTowerFiniteEntryOwnerListing vertices).elements.Nodup := by sorry
theorem publication_final_population_markedTowerFiniteIndependentNativePopulationListing_complete : ∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
    (header : C) (marks : C → Prop) (ret : Option C) (input : ReducibleFlow.Formal.publicationPopulationCarrier
    (ReducibleFlow.Formal.markedTowerFiniteIndependentNativePopulationListing fuel vertices header marks ret)), List.Mem input
    (ReducibleFlow.Formal.markedTowerFiniteIndependentNativePopulationListing fuel vertices header marks ret).elements := by sorry
theorem publication_final_population_markedTowerFiniteIndependentNativePopulationListing_nodup : ∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
    (header : C) (marks : C → Prop) (ret : Option C), (ReducibleFlow.Formal.markedTowerFiniteIndependentNativePopulationListing fuel vertices header marks ret).elements.Nodup := by
    sorry
theorem publication_final_population_markedTowerFiniteOriginalJointCoreGraphListing_complete : ∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C) (header : C) (marks
    : C → Prop) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)), List.Mem
    input (ReducibleFlow.Formal.markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements := by sorry
theorem publication_final_population_markedTowerFiniteOriginalJointCoreGraphListing_nodup : ∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C) (header : C) (marks : C
    → Prop), (ReducibleFlow.Formal.markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.Nodup := by sorry
theorem publication_final_population_markedTowerFinitePhysicalCodesListing_complete : ∀ (fuel : Nat) {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.markedTowerFinitePhysicalCodesListing fuel vertices)), List.Mem input
    (ReducibleFlow.Formal.markedTowerFinitePhysicalCodesListing fuel vertices).elements := by sorry
theorem publication_final_population_markedTowerFinitePhysicalCodesListing_nodup : ∀ (fuel : Nat) {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C),
    (ReducibleFlow.Formal.markedTowerFinitePhysicalCodesListing fuel vertices).elements.Nodup := by sorry
theorem publication_final_population_markedTowerFiniteReturnedCellSourcesListing_complete : ∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C) (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C) (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map
    frame.owner ret)) (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (q : frame.quotient) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.markedTowerFiniteReturnedCellSourcesListing fuel vertices frame marks ret outer children q)), List.Mem
    input (ReducibleFlow.Formal.markedTowerFiniteReturnedCellSourcesListing fuel vertices frame marks ret outer children q).elements := by sorry
theorem publication_final_population_markedTowerFiniteReturnedCellSourcesListing_nodup : ∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C) (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C) (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map
    frame.owner ret)) (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (q : frame.quotient),
    (ReducibleFlow.Formal.markedTowerFiniteReturnedCellSourcesListing fuel vertices frame marks ret outer children q).elements.Nodup := by sorry
theorem publication_final_population_markedTowerFiniteReturnedNonReturnTargetsListing_complete : ∀ {C : Type u} (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (ret : Option C) (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret)) (q : frame.quotient) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)), List.Mem input
    (ReducibleFlow.Formal.markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q).elements := by sorry
theorem publication_final_population_markedTowerFiniteReturnedNonReturnTargetsListing_nodup : ∀ {C : Type u} (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks :
    C → Prop) (ret : Option C) (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret)) (q : frame.quotient),
    (ReducibleFlow.Formal.markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q).elements.Nodup := by sorry
theorem publication_final_population_markedTowerFiniteReturnedSourceTargetsListing_complete : ∀ {C : Type u} (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks :
    C → Prop) (ret : Option C) (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret)) (q : frame.quotient) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.markedTowerFiniteReturnedSourceTargetsListing frame marks ret outer q)), List.Mem input
    (ReducibleFlow.Formal.markedTowerFiniteReturnedSourceTargetsListing frame marks ret outer q).elements := by sorry
theorem publication_final_population_markedTowerFiniteReturnedSourceTargetsListing_nodup : ∀ {C : Type u} (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C
    → Prop) (ret : Option C) (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret)) (q : frame.quotient),
    (ReducibleFlow.Formal.markedTowerFiniteReturnedSourceTargetsListing frame marks ret outer q).elements.Nodup := by sorry
theorem publication_final_population_markedTowerFiniteRoutedCellFixedSignatureSourcesListing_complete : ∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing
    C) (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C) (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks
    (Option.map frame.owner ret)) (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (q : frame.quotient) (fat :
    ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame q) (depth : Nat) (signature : ReducibleFlow.Formal.ColorPopulationVector
    (ReducibleFlow.Formal.markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) (Fin (depth + 1))) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.markedTowerFiniteRoutedCellFixedSignatureSourcesListing fuel vertices frame marks ret outer children q
    fat depth signature)), List.Mem input (ReducibleFlow.Formal.markedTowerFiniteRoutedCellFixedSignatureSourcesListing fuel vertices frame marks ret outer children q fat depth
    signature).elements := by sorry
theorem publication_final_population_markedTowerFiniteRoutedCellFixedSignatureSourcesListing_nodup : ∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
    (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C) (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks
    (Option.map frame.owner ret)) (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (q : frame.quotient) (fat :
    ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame q) (depth : Nat) (signature : ReducibleFlow.Formal.ColorPopulationVector
    (ReducibleFlow.Formal.markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) (Fin (depth + 1))),
    (ReducibleFlow.Formal.markedTowerFiniteRoutedCellFixedSignatureSourcesListing fuel vertices frame marks ret outer children q fat depth signature).elements.Nodup := by sorry
theorem publication_final_population_markedTowerFiniteRoutedCellSourcesListing_complete : ∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C) (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C) (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map
    frame.owner ret)) (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (q : frame.quotient) (fat :
    ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame q) (depth : Nat) (input : ReducibleFlow.Formal.publicationPopulationCarrier
    (ReducibleFlow.Formal.markedTowerFiniteRoutedCellSourcesListing fuel vertices frame marks ret outer children q fat depth)), List.Mem input
    (ReducibleFlow.Formal.markedTowerFiniteRoutedCellSourcesListing fuel vertices frame marks ret outer children q fat depth).elements := by sorry
theorem publication_final_population_markedTowerFiniteRoutedCellSourcesListing_nodup : ∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C) (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C) (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map
    frame.owner ret)) (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (q : frame.quotient) (fat :
    ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame q) (depth : Nat), (ReducibleFlow.Formal.markedTowerFiniteRoutedCellSourcesListing fuel vertices frame marks ret outer
    children q fat depth).elements.Nodup := by sorry
theorem publication_final_population_markedTowerPhysicalLabelAllocationListing_complete : ∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C) (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (input : ReducibleFlow.Formal.publicationPopulationCarrier
    (ReducibleFlow.Formal.markedTowerPhysicalLabelAllocationListing vertices frame marks)), List.Mem input (ReducibleFlow.Formal.markedTowerPhysicalLabelAllocationListing vertices
    frame marks).elements := by sorry
theorem publication_final_population_markedTowerPhysicalLabelAllocationListing_nodup : ∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C) (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop), (ReducibleFlow.Formal.markedTowerPhysicalLabelAllocationListing vertices frame marks).elements.Nodup
    := by sorry
theorem publication_final_population_markedTowerPhysicalLabelChoicesListing_complete : ∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C) (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (input : ReducibleFlow.Formal.publicationPopulationCarrier
    (ReducibleFlow.Formal.markedTowerPhysicalLabelChoicesListing vertices frame marks)), List.Mem input (ReducibleFlow.Formal.markedTowerPhysicalLabelChoicesListing vertices frame
    marks).elements := by sorry
theorem publication_final_population_markedTowerPhysicalLabelChoicesListing_nodup : ∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C) (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop), (ReducibleFlow.Formal.markedTowerPhysicalLabelChoicesListing vertices frame marks).elements.Nodup :=
    by sorry
theorem publication_final_population_markedTowerPhysicalOwnerAssignmentsListing_complete : ∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C) (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (input : ReducibleFlow.Formal.publicationPopulationCarrier
    (ReducibleFlow.Formal.markedTowerPhysicalOwnerAssignmentsListing vertices frame marks)), List.Mem input (ReducibleFlow.Formal.markedTowerPhysicalOwnerAssignmentsListing
    vertices frame marks).elements := by sorry
theorem publication_final_population_markedTowerPhysicalOwnerAssignmentsListing_nodup : ∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C) (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop), (ReducibleFlow.Formal.markedTowerPhysicalOwnerAssignmentsListing vertices frame marks).elements.Nodup
    := by sorry
theorem publication_final_population_markedTowerPhysicalLabelPool_complete : ∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C) (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (color : Bool) (input : ReducibleFlow.Formal.publicationPopulationCarrier
    (ReducibleFlow.Formal.markedTowerPhysicalLabelPool vertices frame marks color)), List.Mem input (ReducibleFlow.Formal.markedTowerPhysicalLabelPool vertices frame marks
    color).elements := by sorry
theorem publication_final_population_markedTowerPhysicalLabelPool_nodup : ∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C) (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (color : Bool), (ReducibleFlow.Formal.markedTowerPhysicalLabelPool vertices frame marks
    color).elements.Nodup := by sorry
theorem publication_final_population_acyclicGraphListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.acyclicGraphListing vertices)), List.Mem input (ReducibleFlow.Formal.acyclicGraphListing
    vertices).elements := by sorry
theorem publication_final_population_acyclicGraphListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V), (ReducibleFlow.Formal.acyclicGraphListing
    vertices).elements.Nodup := by sorry
theorem publication_final_population_acyclicHeaderGraphListing_complete : ∀ {V : Type u} {C : Type v} (tails : ReducibleFlow.Formal.FiniteListing V) (heads :
    ReducibleFlow.Formal.FiniteListing C) (owner : V → C) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.acyclicHeaderGraphListing tails heads
    owner)), List.Mem input (ReducibleFlow.Formal.acyclicHeaderGraphListing tails heads owner).elements := by sorry
theorem publication_final_population_acyclicHeaderGraphListing_nodup : ∀ {V : Type u} {C : Type v} (tails : ReducibleFlow.Formal.FiniteListing V) (heads :
    ReducibleFlow.Formal.FiniteListing C) (owner : V → C), (ReducibleFlow.Formal.acyclicHeaderGraphListing tails heads owner).elements.Nodup := by sorry
theorem publication_final_population_allValidCyclicAssignedStrongFamilyListing_complete : ∀ {slots length : Nat} {sizes : Fin (slots + 1) → Nat} (assignment :
    ReducibleFlow.Formal.CyclicOrbitAssignment length sizes) (input : ReducibleFlow.Formal.publicationPopulationCarrier
    (ReducibleFlow.Formal.allValidCyclicAssignedStrongFamilyListing assignment)), List.Mem input (ReducibleFlow.Formal.allValidCyclicAssignedStrongFamilyListing
    assignment).elements := by sorry
theorem publication_final_population_allValidCyclicAssignedStrongFamilyListing_nodup : ∀ {slots length : Nat} {sizes : Fin (slots + 1) → Nat} (assignment :
    ReducibleFlow.Formal.CyclicOrbitAssignment length sizes), (ReducibleFlow.Formal.allValidCyclicAssignedStrongFamilyListing assignment).elements.Nodup := by sorry
theorem publication_final_population_allValidStrongInvariantAtomListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.allValidStrongInvariantAtomListing vertices permutation)),
    List.Mem input (ReducibleFlow.Formal.allValidStrongInvariantAtomListing vertices permutation).elements := by sorry
theorem publication_final_population_allValidStrongInvariantAtomListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V), (ReducibleFlow.Formal.allValidStrongInvariantAtomListing vertices permutation).elements.Nodup := by sorry
theorem publication_final_population_anchoredInvariantSelectionListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (anchor : V) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.anchoredInvariantSelectionListing vertices
    permutation anchor)), List.Mem input (ReducibleFlow.Formal.anchoredInvariantSelectionListing vertices permutation anchor).elements := by sorry
theorem publication_final_population_anchoredInvariantSelectionListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (anchor : V), (ReducibleFlow.Formal.anchoredInvariantSelectionListing vertices permutation anchor).elements.Nodup := by sorry
theorem publication_final_population_assignmentZeroRegionListing_complete : ∀ {slots length : Nat} {sizes : Fin (slots + 1) → Nat} (assignment :
    ReducibleFlow.Formal.CyclicOrbitAssignment length sizes) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.assignmentZeroRegionListing
    assignment)), List.Mem input (ReducibleFlow.Formal.assignmentZeroRegionListing assignment).elements := by sorry
theorem publication_final_population_assignmentZeroRegionListing_nodup : ∀ {slots length : Nat} {sizes : Fin (slots + 1) → Nat} (assignment :
    ReducibleFlow.Formal.CyclicOrbitAssignment length sizes), (ReducibleFlow.Formal.assignmentZeroRegionListing assignment).elements.Nodup := by sorry
theorem publication_final_population_coverPredicateListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (required : V → Prop) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.coverPredicateListing vertices required)), List.Mem input (ReducibleFlow.Formal.coverPredicateListing
    vertices required).elements := by sorry
theorem publication_final_population_coverPredicateListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (required : V → Prop),
    (ReducibleFlow.Formal.coverPredicateListing vertices required).elements.Nodup := by sorry
theorem publication_final_population_cyclicOrbitAssignmentListing_complete : ∀ {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.cyclicOrbitAssignmentListing length sizes)), List.Mem input
    (ReducibleFlow.Formal.cyclicOrbitAssignmentListing length sizes).elements := by sorry
theorem publication_final_population_cyclicOrbitAssignmentListing_nodup : ∀ {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat),
    (ReducibleFlow.Formal.cyclicOrbitAssignmentListing length sizes).elements.Nodup := by sorry
theorem publication_final_population_dagraphListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.dagraphListing vertices)), List.Mem input (ReducibleFlow.Formal.dagraphListing vertices).elements := by
    sorry
theorem publication_final_population_dagraphListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V), (ReducibleFlow.Formal.dagraphListing
    vertices).elements.Nodup := by sorry
theorem publication_final_population_electionAcceptedHeaderListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (data :
    ReducibleFlow.Formal.ElectionSCCAssembly V) (C : Quotient data.partition) (input : ReducibleFlow.Formal.publicationPopulationCarrier
    (ReducibleFlow.Formal.electionAcceptedHeaderListing vertices data C)), List.Mem input (ReducibleFlow.Formal.electionAcceptedHeaderListing vertices data C).elements := by sorry
theorem publication_final_population_electionAcceptedHeaderListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (data :
    ReducibleFlow.Formal.ElectionSCCAssembly V) (C : Quotient data.partition), (ReducibleFlow.Formal.electionAcceptedHeaderListing vertices data C).elements.Nodup := by sorry
theorem publication_final_population_electionAssemblyListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionAssemblyListing vertices)), List.Mem input (ReducibleFlow.Formal.electionAssemblyListing
    vertices).elements := by sorry
theorem publication_final_population_electionAssemblyListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V), (ReducibleFlow.Formal.electionAssemblyListing
    vertices).elements.Nodup := by sorry
theorem publication_final_population_electionGraphListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (mode : ReducibleFlow.Formal.ElectionMode)
    (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionGraphListing vertices mode)), List.Mem input (ReducibleFlow.Formal.electionGraphListing
    vertices mode).elements := by sorry
theorem publication_final_population_electionGraphListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (mode : ReducibleFlow.Formal.ElectionMode),
    (ReducibleFlow.Formal.electionGraphListing vertices mode).elements.Nodup := by sorry
theorem publication_final_population_electionModeOriginalLoopedGraphListing_complete : ∀ (mode : ReducibleFlow.Formal.ElectionMode) {V : Type} (vertices :
    ReducibleFlow.Formal.FiniteListing V) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionModeOriginalLoopedGraphListing mode vertices)),
    List.Mem input (ReducibleFlow.Formal.electionModeOriginalLoopedGraphListing mode vertices).elements := by sorry
theorem publication_final_population_electionModeOriginalLoopedGraphListing_nodup : ∀ (mode : ReducibleFlow.Formal.ElectionMode) {V : Type} (vertices :
    ReducibleFlow.Formal.FiniteListing V), (ReducibleFlow.Formal.electionModeOriginalLoopedGraphListing mode vertices).elements.Nodup := by sorry
theorem publication_final_population_electionModeOriginalUnlabeledGraphListing_complete : ∀ (mode : ReducibleFlow.Formal.ElectionMode) {V : Type} (vertices :
    ReducibleFlow.Formal.FiniteListing V) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionModeOriginalUnlabeledGraphListing mode
    vertices)), List.Mem input (ReducibleFlow.Formal.electionModeOriginalUnlabeledGraphListing mode vertices).elements := by sorry
theorem publication_final_population_electionModeOriginalUnlabeledGraphListing_nodup : ∀ (mode : ReducibleFlow.Formal.ElectionMode) {V : Type} (vertices :
    ReducibleFlow.Formal.FiniteListing V), (ReducibleFlow.Formal.electionModeOriginalUnlabeledGraphListing mode vertices).elements.Nodup := by sorry
theorem publication_final_population_electionModeOriginalUnlabeledLoopedGraphListing_complete : ∀ (mode : ReducibleFlow.Formal.ElectionMode) {V : Type} (vertices :
    ReducibleFlow.Formal.FiniteListing V) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionModeOriginalUnlabeledLoopedGraphListing mode
    vertices)), List.Mem input (ReducibleFlow.Formal.electionModeOriginalUnlabeledLoopedGraphListing mode vertices).elements := by sorry
theorem publication_final_population_electionModeOriginalUnlabeledLoopedGraphListing_nodup : ∀ (mode : ReducibleFlow.Formal.ElectionMode) {V : Type} (vertices :
    ReducibleFlow.Formal.FiniteListing V), (ReducibleFlow.Formal.electionModeOriginalUnlabeledLoopedGraphListing mode vertices).elements.Nodup := by sorry
theorem publication_final_population_electionRMTAllPhaseOwnerHistogramListing_complete : ∀ {U W : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (targets :
    ReducibleFlow.Formal.FiniteListing W) (source : ReducibleFlow.Formal.LabelIso U U) (target : ReducibleFlow.Formal.LabelIso W W) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionRMTAllPhaseOwnerHistogramListing vertices targets source target)), List.Mem input
    (ReducibleFlow.Formal.electionRMTAllPhaseOwnerHistogramListing vertices targets source target).elements := by sorry
theorem publication_final_population_electionRMTAllPhaseOwnerHistogramListing_nodup : ∀ {U W : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (targets :
    ReducibleFlow.Formal.FiniteListing W) (source : ReducibleFlow.Formal.LabelIso U U) (target : ReducibleFlow.Formal.LabelIso W W),
    (ReducibleFlow.Formal.electionRMTAllPhaseOwnerHistogramListing vertices targets source target).elements.Nodup := by sorry
theorem publication_final_population_electionSPFixedPoleFlagsListing_complete : ∀ (exchange : Bool) (input : ReducibleFlow.Formal.publicationPopulationCarrier
    (ReducibleFlow.Formal.electionSPFixedPoleFlagsListing exchange)), List.Mem input (ReducibleFlow.Formal.electionSPFixedPoleFlagsListing exchange).elements := by sorry
theorem publication_final_population_electionSPFixedPoleFlagsListing_nodup : ∀ (exchange : Bool), (ReducibleFlow.Formal.electionSPFixedPoleFlagsListing exchange).elements.Nodup :=
    by sorry
theorem publication_final_population_electionSPFixedProfileFrameListing_complete : ∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation :
    ReducibleFlow.Formal.LabelIso U U) (exchange : Bool) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionSPFixedProfileFrameListing
    vertices permutation exchange)), List.Mem input (ReducibleFlow.Formal.electionSPFixedProfileFrameListing vertices permutation exchange).elements := by sorry
theorem publication_final_population_electionSPFixedProfileFrameListing_nodup : ∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation :
    ReducibleFlow.Formal.LabelIso U U) (exchange : Bool), (ReducibleFlow.Formal.electionSPFixedProfileFrameListing vertices permutation exchange).elements.Nodup := by sorry
theorem publication_final_population_electionSPNumericJointPopulationListing_complete : ∀ (profile : ReducibleFlow.Formal.NumericCycleProfile) (n : Nat) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionSPNumericJointPopulationListing profile n)), List.Mem input
    (ReducibleFlow.Formal.electionSPNumericJointPopulationListing profile n).elements := by sorry
theorem publication_final_population_electionSPNumericJointPopulationListing_nodup : ∀ (profile : ReducibleFlow.Formal.NumericCycleProfile) (n : Nat),
    (ReducibleFlow.Formal.electionSPNumericJointPopulationListing profile n).elements.Nodup := by sorry
theorem publication_final_population_electionSPOrdinaryCycleOwnerCellListing_complete : ∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation :
    ReducibleFlow.Formal.LabelIso U U) (pattern : ReducibleFlow.Formal.ElectionSPOrdinaryAllCycleOwners permutation) (i : Fin (pattern.fst + 1)) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionSPOrdinaryCycleOwnerCellListing vertices permutation pattern i)), List.Mem input
    (ReducibleFlow.Formal.electionSPOrdinaryCycleOwnerCellListing vertices permutation pattern i).elements := by sorry
theorem publication_final_population_electionSPOrdinaryCycleOwnerCellListing_nodup : ∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation :
    ReducibleFlow.Formal.LabelIso U U) (pattern : ReducibleFlow.Formal.ElectionSPOrdinaryAllCycleOwners permutation) (i : Fin (pattern.fst + 1)),
    (ReducibleFlow.Formal.electionSPOrdinaryCycleOwnerCellListing vertices permutation pattern i).elements.Nodup := by sorry
theorem publication_final_population_electionSPOrdinaryOwnerHistogramListing_complete : ∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation :
    ReducibleFlow.Formal.LabelIso U U) {n : Nat} (joints : ReducibleFlow.Formal.ElectionSPOrdinaryFixedJointTuple permutation n) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionSPOrdinaryOwnerHistogramListing vertices permutation joints)), List.Mem input
    (ReducibleFlow.Formal.electionSPOrdinaryOwnerHistogramListing vertices permutation joints).elements := by sorry
theorem publication_final_population_electionSPOrdinaryOwnerHistogramListing_nodup : ∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation :
    ReducibleFlow.Formal.LabelIso U U) {n : Nat} (joints : ReducibleFlow.Formal.ElectionSPOrdinaryFixedJointTuple permutation n),
    (ReducibleFlow.Formal.electionSPOrdinaryOwnerHistogramListing vertices permutation joints).elements.Nodup := by sorry
theorem publication_final_population_electionSPOrdinaryOwnerOrbitListing_complete : ∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation :
    ReducibleFlow.Formal.LabelIso U U) {n : Nat} (joints : ReducibleFlow.Formal.ElectionSPOrdinaryFixedJointTuple permutation n) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionSPOrdinaryOwnerOrbitListing vertices permutation joints)), List.Mem input
    (ReducibleFlow.Formal.electionSPOrdinaryOwnerOrbitListing vertices permutation joints).elements := by sorry
theorem publication_final_population_electionSPOrdinaryOwnerOrbitListing_nodup : ∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation :
    ReducibleFlow.Formal.LabelIso U U) {n : Nat} (joints : ReducibleFlow.Formal.ElectionSPOrdinaryFixedJointTuple permutation n),
    (ReducibleFlow.Formal.electionSPOrdinaryOwnerOrbitListing vertices permutation joints).elements.Nodup := by sorry
theorem publication_final_population_electionSPOrdinaryPositiveJointOrderListing_complete : ∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation :
    ReducibleFlow.Formal.LabelIso U U) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionSPOrdinaryPositiveJointOrderListing vertices
    permutation)), List.Mem input (ReducibleFlow.Formal.electionSPOrdinaryPositiveJointOrderListing vertices permutation).elements := by sorry
theorem publication_final_population_electionSPOrdinaryPositiveJointOrderListing_nodup : ∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation :
    ReducibleFlow.Formal.LabelIso U U), (ReducibleFlow.Formal.electionSPOrdinaryPositiveJointOrderListing vertices permutation).elements.Nodup := by sorry
theorem publication_final_population_electionSPOrdinaryRemainingListing_complete : ∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) {permutation :
    ReducibleFlow.Formal.LabelIso U U} {n : Nat} (joints : ReducibleFlow.Formal.ElectionSPOrdinaryFixedJointTuple permutation n) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionSPOrdinaryRemainingListing vertices joints)), List.Mem input
    (ReducibleFlow.Formal.electionSPOrdinaryRemainingListing vertices joints).elements := by sorry
theorem publication_final_population_electionSPOrdinaryRemainingListing_nodup : ∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) {permutation :
    ReducibleFlow.Formal.LabelIso U U} {n : Nat} (joints : ReducibleFlow.Formal.ElectionSPOrdinaryFixedJointTuple permutation n),
    (ReducibleFlow.Formal.electionSPOrdinaryRemainingListing vertices joints).elements.Nodup := by sorry
theorem publication_final_population_electionSPReflectedHistogramListing_complete : ∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (source :
    ReducibleFlow.Formal.LabelIso U U) (m : Nat) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionSPReflectedHistogramListing vertices
    source m)), List.Mem input (ReducibleFlow.Formal.electionSPReflectedHistogramListing vertices source m).elements := by sorry
theorem publication_final_population_electionSPReflectedHistogramListing_nodup : ∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (source :
    ReducibleFlow.Formal.LabelIso U U) (m : Nat), (ReducibleFlow.Formal.electionSPReflectedHistogramListing vertices source m).elements.Nodup := by sorry
theorem publication_final_population_electionSPReversingPositiveJointOrderListing_complete : ∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionSPReversingPositiveJointOrderListing vertices)), List.Mem input
    (ReducibleFlow.Formal.electionSPReversingPositiveJointOrderListing vertices).elements := by sorry
theorem publication_final_population_electionSPReversingPositiveJointOrderListing_nodup : ∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U),
    (ReducibleFlow.Formal.electionSPReversingPositiveJointOrderListing vertices).elements.Nodup := by sorry
theorem publication_final_population_electionT2ActualLeafOrbitListing_complete : ∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (selected : V → Prop) (selectedAction : ∀ (v : V), selected v ↔ selected (permutation.forward v)) (forest :
    ReducibleFlow.Formal.ElectionT2EqParentForest permutation selected) (input : ReducibleFlow.Formal.publicationPopulationCarrier
    (ReducibleFlow.Formal.electionT2ActualLeafOrbitListing vertices permutation selected selectedAction forest)), List.Mem input
    (ReducibleFlow.Formal.electionT2ActualLeafOrbitListing vertices permutation selected selectedAction forest).elements := by sorry
theorem publication_final_population_electionT2ActualLeafOrbitListing_nodup : ∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (selected : V → Prop) (selectedAction : ∀ (v : V), selected v ↔ selected (permutation.forward v)) (forest :
    ReducibleFlow.Formal.ElectionT2EqParentForest permutation selected), (ReducibleFlow.Formal.electionT2ActualLeafOrbitListing vertices permutation selected selectedAction
    forest).elements.Nodup := by sorry
theorem publication_final_population_electionT2EqOriginalFixedSelectedSomeStrongListing_complete : ∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (selected : V → Prop) (input : ReducibleFlow.Formal.publicationPopulationCarrier
    (ReducibleFlow.Formal.electionT2EqOriginalFixedSelectedSomeStrongListing vertices permutation selected)), List.Mem input
    (ReducibleFlow.Formal.electionT2EqOriginalFixedSelectedSomeStrongListing vertices permutation selected).elements := by sorry
theorem publication_final_population_electionT2EqOriginalFixedSelectedSomeStrongListing_nodup : ∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (selected : V → Prop), (ReducibleFlow.Formal.electionT2EqOriginalFixedSelectedSomeStrongListing vertices permutation selected).elements.Nodup
    := by sorry
theorem publication_final_population_electionT2EqOriginalFixedSomeStrongListing_complete : ∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionT2EqOriginalFixedSomeStrongListing vertices
    permutation)), List.Mem input (ReducibleFlow.Formal.electionT2EqOriginalFixedSomeStrongListing vertices permutation).elements := by sorry
theorem publication_final_population_electionT2EqOriginalFixedSomeStrongListing_nodup : ∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V), (ReducibleFlow.Formal.electionT2EqOriginalFixedSomeStrongListing vertices permutation).elements.Nodup := by sorry
theorem publication_final_population_electionT2SourcePayloadCounterKeyListing_complete : ∀ {N : Type} (vertices : ReducibleFlow.Formal.FiniteListing N) (nodes : N → Nat × List Nat)
    (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionT2SourcePayloadCounterKeyListing vertices nodes)), List.Mem input
    (ReducibleFlow.Formal.electionT2SourcePayloadCounterKeyListing vertices nodes).elements := by sorry
theorem publication_final_population_electionT2SourcePayloadCounterKeyListing_nodup : ∀ {N : Type} (vertices : ReducibleFlow.Formal.FiniteListing N) (nodes : N → Nat × List Nat),
    (ReducibleFlow.Formal.electionT2SourcePayloadCounterKeyListing vertices nodes).elements.Nodup := by sorry
theorem publication_final_population_electionUnderlyingListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionUnderlyingListing vertices)), List.Mem input (ReducibleFlow.Formal.electionUnderlyingListing
    vertices).elements := by sorry
theorem publication_final_population_electionUnderlyingListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V),
    (ReducibleFlow.Formal.electionUnderlyingListing vertices).elements.Nodup := by sorry
theorem publication_final_population_electionUnmarkedAcceptedSystemListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (partition : Setoid V)
    (regions : ReducibleFlow.Formal.ElectionPartitionRegions partition) (marked : Quotient partition → Prop) (cross : ReducibleFlow.Formal.ElectionMarkedCrossGraph partition
    marked) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionUnmarkedAcceptedSystemListing vertices partition regions marked cross)),
    List.Mem input (ReducibleFlow.Formal.electionUnmarkedAcceptedSystemListing vertices partition regions marked cross).elements := by sorry
theorem publication_final_population_electionUnmarkedAcceptedSystemListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (partition : Setoid V) (regions
    : ReducibleFlow.Formal.ElectionPartitionRegions partition) (marked : Quotient partition → Prop) (cross : ReducibleFlow.Formal.ElectionMarkedCrossGraph partition marked),
    (ReducibleFlow.Formal.electionUnmarkedAcceptedSystemListing vertices partition regions marked cross).elements.Nodup := by sorry
theorem publication_final_population_equivariantAcyclicHeaderGraphListing_complete : ∀ {B : Type w} {J : Type z} (tails : ReducibleFlow.Formal.FiniteListing B) (heads :
    ReducibleFlow.Formal.FiniteListing J) (owner : B → J) (tailPermutation : ReducibleFlow.Formal.LabelIso B B) (headPermutation : ReducibleFlow.Formal.LabelIso J J) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation)), List.Mem input
    (ReducibleFlow.Formal.equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation).elements := by sorry
theorem publication_final_population_equivariantAcyclicHeaderGraphListing_nodup : ∀ {B : Type w} {J : Type z} (tails : ReducibleFlow.Formal.FiniteListing B) (heads :
    ReducibleFlow.Formal.FiniteListing J) (owner : B → J) (tailPermutation : ReducibleFlow.Formal.LabelIso B B) (headPermutation : ReducibleFlow.Formal.LabelIso J J),
    (ReducibleFlow.Formal.equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation).elements.Nodup := by sorry
theorem publication_final_population_equivariantMarkedPartitionSplitListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.equivariantMarkedPartitionSplitListing vertices
    permutation)), List.Mem input (ReducibleFlow.Formal.equivariantMarkedPartitionSplitListing vertices permutation).elements := by sorry
theorem publication_final_population_equivariantMarkedPartitionSplitListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V), (ReducibleFlow.Formal.equivariantMarkedPartitionSplitListing vertices permutation).elements.Nodup := by sorry
theorem publication_final_population_equivariantMarkedSourceHeaderGraphListing_complete : ∀ {V : Type u} {I : Type v} (tails : ReducibleFlow.Formal.FiniteListing V) (heads :
    ReducibleFlow.Formal.FiniteListing I) (owner : V → I) (required : I → Prop) (tailPermutation : ReducibleFlow.Formal.LabelIso V V) (headPermutation :
    ReducibleFlow.Formal.LabelIso I I) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.equivariantMarkedSourceHeaderGraphListing tails heads owner
    required tailPermutation headPermutation)), List.Mem input (ReducibleFlow.Formal.equivariantMarkedSourceHeaderGraphListing tails heads owner required tailPermutation
    headPermutation).elements := by sorry
theorem publication_final_population_equivariantMarkedSourceHeaderGraphListing_nodup : ∀ {V : Type u} {I : Type v} (tails : ReducibleFlow.Formal.FiniteListing V) (heads :
    ReducibleFlow.Formal.FiniteListing I) (owner : V → I) (required : I → Prop) (tailPermutation : ReducibleFlow.Formal.LabelIso V V) (headPermutation :
    ReducibleFlow.Formal.LabelIso I I), (ReducibleFlow.Formal.equivariantMarkedSourceHeaderGraphListing tails heads owner required tailPermutation headPermutation).elements.Nodup
    := by sorry
theorem publication_final_population_equivariantPartitionRegionFamilyListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {permutation :
    ReducibleFlow.Formal.LabelIso V V} (partition : ReducibleFlow.Formal.EquivariantSetPartition permutation) (input : ReducibleFlow.Formal.publicationPopulationCarrier
    (ReducibleFlow.Formal.equivariantPartitionRegionFamilyListing vertices partition)), List.Mem input (ReducibleFlow.Formal.equivariantPartitionRegionFamilyListing vertices
    partition).elements := by sorry
theorem publication_final_population_equivariantPartitionRegionFamilyListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {permutation :
    ReducibleFlow.Formal.LabelIso V V} (partition : ReducibleFlow.Formal.EquivariantSetPartition permutation), (ReducibleFlow.Formal.equivariantPartitionRegionFamilyListing
    vertices partition).elements.Nodup := by sorry
theorem publication_final_population_equivariantSectionListing_complete : ∀ {I : Type u} (indices : ReducibleFlow.Formal.FiniteListing I) (permutation :
    ReducibleFlow.Formal.LabelIso I I) (fiber : I → Type w) (listings : (i : I) → ReducibleFlow.Formal.FiniteListing (fiber i)) (step : (i : I) → fiber i → fiber
    (permutation.forward i)) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.equivariantSectionListing indices permutation fiber listings step)),
    List.Mem input (ReducibleFlow.Formal.equivariantSectionListing indices permutation fiber listings step).elements := by sorry
theorem publication_final_population_equivariantSectionListing_nodup : ∀ {I : Type u} (indices : ReducibleFlow.Formal.FiniteListing I) (permutation : ReducibleFlow.Formal.LabelIso
    I I) (fiber : I → Type w) (listings : (i : I) → ReducibleFlow.Formal.FiniteListing (fiber i)) (step : (i : I) → fiber i → fiber (permutation.forward i)),
    (ReducibleFlow.Formal.equivariantSectionListing indices permutation fiber listings step).elements.Nodup := by sorry
theorem publication_final_population_equivariantSetPartitionListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.equivariantSetPartitionListing vertices permutation)),
    List.Mem input (ReducibleFlow.Formal.equivariantSetPartitionListing vertices permutation).elements := by sorry
theorem publication_final_population_equivariantSetPartitionListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V), (ReducibleFlow.Formal.equivariantSetPartitionListing vertices permutation).elements.Nodup := by sorry
theorem publication_final_population_exactSingleBlockOrbitListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (length : Nat) (anchor : V) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.exactSingleBlockOrbitListing
    vertices permutation length anchor)), List.Mem input (ReducibleFlow.Formal.exactSingleBlockOrbitListing vertices permutation length anchor).elements := by sorry
theorem publication_final_population_exactSingleBlockOrbitListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (length : Nat) (anchor : V), (ReducibleFlow.Formal.exactSingleBlockOrbitListing vertices permutation length anchor).elements.Nodup := by
    sorry
theorem publication_final_population_exactSingleOrbitDecoratedPartitionListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (length : Nat) (anchor : V) (input : ReducibleFlow.Formal.publicationPopulationCarrier
    (ReducibleFlow.Formal.exactSingleOrbitDecoratedPartitionListing vertices permutation length anchor)), List.Mem input
    (ReducibleFlow.Formal.exactSingleOrbitDecoratedPartitionListing vertices permutation length anchor).elements := by sorry
theorem publication_final_population_exactSingleOrbitDecoratedPartitionListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (length : Nat) (anchor : V), (ReducibleFlow.Formal.exactSingleOrbitDecoratedPartitionListing vertices permutation length
    anchor).elements.Nodup := by sorry
theorem publication_final_population_fiberColorPopulationMatrixListing_complete : ∀ {V : Type u} {C : Type w} (vertices : ReducibleFlow.Formal.FiniteListing V) (classes :
    ReducibleFlow.Formal.FiniteListing C) (tag : V → C) (cells : C → Type z) (cellClasses : (c : C) → ReducibleFlow.Formal.FiniteListing (cells c)) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.fiberColorPopulationMatrixListing vertices classes tag cells cellClasses)), List.Mem input
    (ReducibleFlow.Formal.fiberColorPopulationMatrixListing vertices classes tag cells cellClasses).elements := by sorry
theorem publication_final_population_fiberColorPopulationMatrixListing_nodup : ∀ {V : Type u} {C : Type w} (vertices : ReducibleFlow.Formal.FiniteListing V) (classes :
    ReducibleFlow.Formal.FiniteListing C) (tag : V → C) (cells : C → Type z) (cellClasses : (c : C) → ReducibleFlow.Formal.FiniteListing (cells c)),
    (ReducibleFlow.Formal.fiberColorPopulationMatrixListing vertices classes tag cells cellClasses).elements.Nodup := by sorry
theorem publication_final_population_fixedElectionGraphListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (mode :
    ReducibleFlow.Formal.ElectionMode) (permutation : ReducibleFlow.Formal.LabelIso V V) (input : ReducibleFlow.Formal.publicationPopulationCarrier
    (ReducibleFlow.Formal.fixedElectionGraphListing vertices mode permutation)), List.Mem input (ReducibleFlow.Formal.fixedElectionGraphListing vertices mode permutation).elements
    := by sorry
theorem publication_final_population_fixedElectionGraphListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (mode : ReducibleFlow.Formal.ElectionMode)
    (permutation : ReducibleFlow.Formal.LabelIso V V), (ReducibleFlow.Formal.fixedElectionGraphListing vertices mode permutation).elements.Nodup := by sorry
theorem publication_final_population_fixedElectionSCCOrbitAcceptedHeaderListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (data : ReducibleFlow.Formal.ElectionSCCAssembly V) (fixed : ReducibleFlow.Formal.electionRelationFixed permutation data.relation) (orbit :
    ReducibleFlow.Formal.StrongSetBlockOrbit (ReducibleFlow.Formal.fixedElectionSCCPartition permutation data fixed)) (input : ReducibleFlow.Formal.publicationPopulationCarrier
    (ReducibleFlow.Formal.fixedElectionSCCOrbitAcceptedHeaderListing vertices permutation data fixed orbit)), List.Mem input
    (ReducibleFlow.Formal.fixedElectionSCCOrbitAcceptedHeaderListing vertices permutation data fixed orbit).elements := by sorry
theorem publication_final_population_fixedElectionSCCOrbitAcceptedHeaderListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (data : ReducibleFlow.Formal.ElectionSCCAssembly V) (fixed : ReducibleFlow.Formal.electionRelationFixed permutation data.relation) (orbit :
    ReducibleFlow.Formal.StrongSetBlockOrbit (ReducibleFlow.Formal.fixedElectionSCCPartition permutation data fixed)),
    (ReducibleFlow.Formal.fixedElectionSCCOrbitAcceptedHeaderListing vertices permutation data fixed orbit).elements.Nodup := by sorry
theorem publication_final_population_fixedElectionSCCOrbitListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (data : ReducibleFlow.Formal.ElectionSCCAssembly V) (fixed : ReducibleFlow.Formal.electionRelationFixed permutation data.relation) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.fixedElectionSCCOrbitListing vertices permutation data fixed)), List.Mem input
    (ReducibleFlow.Formal.fixedElectionSCCOrbitListing vertices permutation data fixed).elements := by sorry
theorem publication_final_population_fixedElectionSCCOrbitListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (data : ReducibleFlow.Formal.ElectionSCCAssembly V) (fixed : ReducibleFlow.Formal.electionRelationFixed permutation data.relation),
    (ReducibleFlow.Formal.fixedElectionSCCOrbitListing vertices permutation data fixed).elements.Nodup := by sorry
theorem publication_final_population_fixedElectionUnderlyingSCCAssemblyListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.fixedElectionUnderlyingSCCAssemblyListing vertices
    permutation)), List.Mem input (ReducibleFlow.Formal.fixedElectionUnderlyingSCCAssemblyListing vertices permutation).elements := by sorry
theorem publication_final_population_fixedElectionUnderlyingSCCAssemblyListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V), (ReducibleFlow.Formal.fixedElectionUnderlyingSCCAssemblyListing vertices permutation).elements.Nodup := by sorry
theorem publication_final_population_fixedElectionUnmarkedAcceptedSystemListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {permutation :
    ReducibleFlow.Formal.LabelIso V V} (partition : ReducibleFlow.Formal.EquivariantSetPartition permutation) (regions : ReducibleFlow.Formal.StrongSetAtomSection partition
    Bool.false) (marked : ReducibleFlow.Formal.InvariantPredicate (ReducibleFlow.Formal.equivariantPartitionBlockPermutation partition)) (cross :
    ReducibleFlow.Formal.FixedElectionMarkedCrossGraph partition marked) (input : ReducibleFlow.Formal.publicationPopulationCarrier
    (ReducibleFlow.Formal.fixedElectionUnmarkedAcceptedSystemListing vertices partition regions marked cross)), List.Mem input
    (ReducibleFlow.Formal.fixedElectionUnmarkedAcceptedSystemListing vertices partition regions marked cross).elements := by sorry
theorem publication_final_population_fixedElectionUnmarkedAcceptedSystemListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {permutation :
    ReducibleFlow.Formal.LabelIso V V} (partition : ReducibleFlow.Formal.EquivariantSetPartition permutation) (regions : ReducibleFlow.Formal.StrongSetAtomSection partition
    Bool.false) (marked : ReducibleFlow.Formal.InvariantPredicate (ReducibleFlow.Formal.equivariantPartitionBlockPermutation partition)) (cross :
    ReducibleFlow.Formal.FixedElectionMarkedCrossGraph partition marked), (ReducibleFlow.Formal.fixedElectionUnmarkedAcceptedSystemListing vertices partition regions marked
    cross).elements.Nodup := by sorry
theorem publication_final_population_fixedSingleSourceDAGListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.fixedSingleSourceDAGListing vertices)), List.Mem input (ReducibleFlow.Formal.fixedSingleSourceDAGListing
    vertices).elements := by sorry
theorem publication_final_population_fixedSingleSourceDAGListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V),
    (ReducibleFlow.Formal.fixedSingleSourceDAGListing vertices).elements.Nodup := by sorry
theorem publication_final_population_fixedSourceMarkedSinkDAGListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (r : V) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.fixedSourceMarkedSinkDAGListing vertices r)), List.Mem input
    (ReducibleFlow.Formal.fixedSourceMarkedSinkDAGListing vertices r).elements := by sorry
theorem publication_final_population_fixedSourceMarkedSinkDAGListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (r : V),
    (ReducibleFlow.Formal.fixedSourceMarkedSinkDAGListing vertices r).elements.Nodup := by sorry
theorem publication_final_population_flatMarkedConeListing_complete : ∀ {C : Type u} (cones : ReducibleFlow.Formal.FiniteListing C) (portal : C) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.flatMarkedConeListing cones portal)), List.Mem input (ReducibleFlow.Formal.flatMarkedConeListing cones
    portal).elements := by sorry
theorem publication_final_population_flatMarkedConeListing_nodup : ∀ {C : Type u} (cones : ReducibleFlow.Formal.FiniteListing C) (portal : C),
    (ReducibleFlow.Formal.flatMarkedConeListing cones portal).elements.Nodup := by sorry
theorem publication_final_population_flatMarkedLabelCodeListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h m : V) (groups : List Nat) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.flatMarkedLabelCodeListing vertices h m groups)), List.Mem input
    (ReducibleFlow.Formal.flatMarkedLabelCodeListing vertices h m groups).elements := by sorry
theorem publication_final_population_flatMarkedLabelCodeListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h m : V) (groups : List Nat),
    (ReducibleFlow.Formal.flatMarkedLabelCodeListing vertices h m groups).elements.Nodup := by sorry
theorem publication_final_population_flatMarkedLabelFrameListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {h m : V} (different : m ≠ h) (groups :
    List Nat) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.flatMarkedLabelFrameListing vertices different groups)), List.Mem input
    (ReducibleFlow.Formal.flatMarkedLabelFrameListing vertices different groups).elements := by sorry
theorem publication_final_population_flatMarkedLabelFrameListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {h m : V} (different : m ≠ h) (groups :
    List Nat), (ReducibleFlow.Formal.flatMarkedLabelFrameListing vertices different groups).elements.Nodup := by sorry
theorem publication_final_population_flatMarkedManuscriptProfileShellCodeListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {h x : V} (different :
    x ≠ h) (shape : ReducibleFlow.Formal.FlatMarkedLiteralShapeKey vertices.elements.length) (input : ReducibleFlow.Formal.publicationPopulationCarrier
    (ReducibleFlow.Formal.flatMarkedManuscriptProfileShellCodeListing vertices different shape)), List.Mem input (ReducibleFlow.Formal.flatMarkedManuscriptProfileShellCodeListing
    vertices different shape).elements := by sorry
theorem publication_final_population_flatMarkedManuscriptProfileShellCodeListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {h x : V} (different : x ≠
    h) (shape : ReducibleFlow.Formal.FlatMarkedLiteralShapeKey vertices.elements.length), (ReducibleFlow.Formal.flatMarkedManuscriptProfileShellCodeListing vertices different
    shape).elements.Nodup := by sorry
theorem publication_final_population_flatMarkedPortalAllocationListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {h x : V} (different : x ≠ h)
    (groups : List Nat) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.flatMarkedPortalAllocationListing vertices different groups)), List.Mem
    input (ReducibleFlow.Formal.flatMarkedPortalAllocationListing vertices different groups).elements := by sorry
theorem publication_final_population_flatMarkedPortalAllocationListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {h x : V} (different : x ≠ h)
    (groups : List Nat), (ReducibleFlow.Formal.flatMarkedPortalAllocationListing vertices different groups).elements.Nodup := by sorry
theorem publication_final_population_flatMarkedPortalBitsListing_complete : ∀ {L P : Type u} (pool : ReducibleFlow.Formal.FiniteListing P) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.flatMarkedPortalBitsListing (L := L) pool)), List.Mem input
    (ReducibleFlow.Formal.flatMarkedPortalBitsListing (L := L) pool).elements := by sorry
theorem publication_final_population_flatMarkedPortalBitsListing_nodup : ∀ {L P : Type u} (pool : ReducibleFlow.Formal.FiniteListing P),
    (ReducibleFlow.Formal.flatMarkedPortalBitsListing (L := L) pool).elements.Nodup := by sorry
theorem publication_final_population_flatMarkedWholeIsGraphListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h x r : V) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.flatMarkedWholeIsGraphListing vertices h x r)), List.Mem input
    (ReducibleFlow.Formal.flatMarkedWholeIsGraphListing vertices h x r).elements := by sorry
theorem publication_final_population_flatMarkedWholeIsGraphListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h x r : V),
    (ReducibleFlow.Formal.flatMarkedWholeIsGraphListing vertices h x r).elements.Nodup := by sorry
theorem publication_final_population_flatMarkedWholeValidGraphListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h x : V) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.flatMarkedWholeValidGraphListing vertices h x)), List.Mem input
    (ReducibleFlow.Formal.flatMarkedWholeValidGraphListing vertices h x).elements := by sorry
theorem publication_final_population_flatMarkedWholeValidGraphListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h x : V),
    (ReducibleFlow.Formal.flatMarkedWholeValidGraphListing vertices h x).elements.Nodup := by sorry
theorem publication_final_population_flatStrongGraphListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h : V) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.flatStrongGraphListing vertices h)), List.Mem input (ReducibleFlow.Formal.flatStrongGraphListing
    vertices h).elements := by sorry
theorem publication_final_population_flatStrongGraphListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h : V),
    (ReducibleFlow.Formal.flatStrongGraphListing vertices h).elements.Nodup := by sorry
theorem publication_final_population_groupActionOrbitListing_complete : ∀ {G : Type u} {X : Type v} (action : ReducibleFlow.Formal.FiniteGroupAction G X) (objects :
    ReducibleFlow.Formal.FiniteListing X) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.groupActionOrbitListing action objects)), List.Mem input
    (ReducibleFlow.Formal.groupActionOrbitListing action objects).elements := by sorry
theorem publication_final_population_groupActionOrbitListing_nodup : ∀ {G : Type u} {X : Type v} (action : ReducibleFlow.Formal.FiniteGroupAction G X) (objects :
    ReducibleFlow.Formal.FiniteListing X), (ReducibleFlow.Formal.groupActionOrbitListing action objects).elements.Nodup := by sorry
theorem publication_final_population_headerCrossListing_complete : ∀ {V : Type u} {C : Type v} (tails : ReducibleFlow.Formal.FiniteListing V) (heads :
    ReducibleFlow.Formal.FiniteListing C) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.headerCrossListing tails heads)), List.Mem input
    (ReducibleFlow.Formal.headerCrossListing tails heads).elements := by sorry
theorem publication_final_population_headerCrossListing_nodup : ∀ {V : Type u} {C : Type v} (tails : ReducibleFlow.Formal.FiniteListing V) (heads :
    ReducibleFlow.Formal.FiniteListing C), (ReducibleFlow.Formal.headerCrossListing tails heads).elements.Nodup := by sorry
theorem publication_final_population_inflationPhysicalCellListing_complete : ∀ {core : ReducibleFlow.Formal.MarkedStrongState} {V : Type v} (frame :
    ReducibleFlow.Formal.CanonicalCoreInflationFrame core V) (q : core.carrier) (input : ReducibleFlow.Formal.publicationPopulationCarrier
    (ReducibleFlow.Formal.inflationPhysicalCellListing frame q)), List.Mem input (ReducibleFlow.Formal.inflationPhysicalCellListing frame q).elements := by sorry
theorem publication_final_population_inflationPhysicalCellListing_nodup : ∀ {core : ReducibleFlow.Formal.MarkedStrongState} {V : Type v} (frame :
    ReducibleFlow.Formal.CanonicalCoreInflationFrame core V) (q : core.carrier), (ReducibleFlow.Formal.inflationPhysicalCellListing frame q).elements.Nodup := by sorry
theorem publication_final_population_inflationPositionListing_complete : ∀ (core : ReducibleFlow.Formal.MarkedStrongState) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.inflationPositionListing core)), List.Mem input (ReducibleFlow.Formal.inflationPositionListing
    core).elements := by sorry
theorem publication_final_population_inflationPositionListing_nodup : ∀ (core : ReducibleFlow.Formal.MarkedStrongState), (ReducibleFlow.Formal.inflationPositionListing
    core).elements.Nodup := by sorry
theorem publication_final_population_invariantPredicateListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.invariantPredicateListing vertices permutation)), List.Mem
    input (ReducibleFlow.Formal.invariantPredicateListing vertices permutation).elements := by sorry
theorem publication_final_population_invariantPredicateListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso
    V V), (ReducibleFlow.Formal.invariantPredicateListing vertices permutation).elements.Nodup := by sorry
theorem publication_final_population_markedSourceHeaderGraphListing_complete : ∀ {V : Type u} {C : Type v} (tails : ReducibleFlow.Formal.FiniteListing V) (heads :
    ReducibleFlow.Formal.FiniteListing C) (owner : V → C) (required : C → Prop) (input : ReducibleFlow.Formal.publicationPopulationCarrier
    (ReducibleFlow.Formal.markedSourceHeaderGraphListing tails heads owner required)), List.Mem input (ReducibleFlow.Formal.markedSourceHeaderGraphListing tails heads owner
    required).elements := by sorry
theorem publication_final_population_markedSourceHeaderGraphListing_nodup : ∀ {V : Type u} {C : Type v} (tails : ReducibleFlow.Formal.FiniteListing V) (heads :
    ReducibleFlow.Formal.FiniteListing C) (owner : V → C) (required : C → Prop), (ReducibleFlow.Formal.markedSourceHeaderGraphListing tails heads owner required).elements.Nodup :=
    by sorry
theorem publication_final_population_optionalQuotientClasses_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {selected : V → Prop} (forest :
    ReducibleFlow.Formal.ParentForest V selected) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.optionalQuotientClasses vertices forest)),
    List.Mem input (ReducibleFlow.Formal.optionalQuotientClasses vertices forest).elements := by sorry
theorem publication_final_population_optionalQuotientClasses_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {selected : V → Prop} (forest :
    ReducibleFlow.Formal.ParentForest V selected), (ReducibleFlow.Formal.optionalQuotientClasses vertices forest).elements.Nodup := by sorry
theorem publication_final_population_optionalQuotientSlotListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {selected : V → Prop} {forest :
    ReducibleFlow.Formal.ParentForest V selected} (owners : ReducibleFlow.Formal.ForestOwners forest) (allowed : V → Prop) (quotient : ReducibleFlow.Formal.ForestRoot forest →
    ReducibleFlow.Formal.ForestRoot forest → Prop) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.optionalQuotientSlotListing vertices owners
    allowed quotient)), List.Mem input (ReducibleFlow.Formal.optionalQuotientSlotListing vertices owners allowed quotient).elements := by sorry
theorem publication_final_population_optionalQuotientSlotListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {selected : V → Prop} {forest :
    ReducibleFlow.Formal.ParentForest V selected} (owners : ReducibleFlow.Formal.ForestOwners forest) (allowed : V → Prop) (quotient : ReducibleFlow.Formal.ForestRoot forest →
    ReducibleFlow.Formal.ForestRoot forest → Prop), (ReducibleFlow.Formal.optionalQuotientSlotListing vertices owners allowed quotient).elements.Nodup := by sorry
theorem publication_final_population_originalMarkedStrongGraphListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h : V) (marks : V → Prop) (input
    : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.originalMarkedStrongGraphListing vertices h marks)), List.Mem input
    (ReducibleFlow.Formal.originalMarkedStrongGraphListing vertices h marks).elements := by sorry
theorem publication_final_population_originalMarkedStrongGraphListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h : V) (marks : V → Prop),
    (ReducibleFlow.Formal.originalMarkedStrongGraphListing vertices h marks).elements.Nodup := by sorry
theorem publication_final_population_permutationFixedPointListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.permutationFixedPointListing vertices permutation)),
    List.Mem input (ReducibleFlow.Formal.permutationFixedPointListing vertices permutation).elements := by sorry
theorem publication_final_population_permutationFixedPointListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V), (ReducibleFlow.Formal.permutationFixedPointListing vertices permutation).elements.Nodup := by sorry
theorem publication_final_population_physicalCoreAddedLabelListing_complete : ∀ {V : Type u} {vertices : ReducibleFlow.Formal.FiniteListing V} {h : V} {marks : V → Prop} (core :
    ReducibleFlow.Formal.PhysicalCoreDescriptor vertices h marks) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.physicalCoreAddedLabelListing
    core)), List.Mem input (ReducibleFlow.Formal.physicalCoreAddedLabelListing core).elements := by sorry
theorem publication_final_population_physicalCoreAddedLabelListing_nodup : ∀ {V : Type u} {vertices : ReducibleFlow.Formal.FiniteListing V} {h : V} {marks : V → Prop} (core :
    ReducibleFlow.Formal.PhysicalCoreDescriptor vertices h marks), (ReducibleFlow.Formal.physicalCoreAddedLabelListing core).elements.Nodup := by sorry
theorem publication_final_population_physicalCoreOwnerListing_complete : ∀ {V : Type u} {vertices : ReducibleFlow.Formal.FiniteListing V} {h : V} {marks : V → Prop} (core :
    ReducibleFlow.Formal.PhysicalCoreDescriptor vertices h marks) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.physicalCoreOwnerListing core)),
    List.Mem input (ReducibleFlow.Formal.physicalCoreOwnerListing core).elements := by sorry
theorem publication_final_population_physicalCoreOwnerListing_nodup : ∀ {V : Type u} {vertices : ReducibleFlow.Formal.FiniteListing V} {h : V} {marks : V → Prop} (core :
    ReducibleFlow.Formal.PhysicalCoreDescriptor vertices h marks), (ReducibleFlow.Formal.physicalCoreOwnerListing core).elements.Nodup := by sorry
theorem publication_final_population_pointedRegionListing_complete : ∀ {V : Type u} (listing : ReducibleFlow.Formal.FiniteListing V) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.pointedRegionListing listing)), List.Mem input (ReducibleFlow.Formal.pointedRegionListing
    listing).elements := by sorry
theorem publication_final_population_pointedRegionListing_nodup : ∀ {V : Type u} (listing : ReducibleFlow.Formal.FiniteListing V), (ReducibleFlow.Formal.pointedRegionListing
    listing).elements.Nodup := by sorry
theorem publication_final_population_remainingCycleListing_complete : ∀ {I : Type u} (cycles : ReducibleFlow.Formal.FiniteListing I) (anchor : I) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.remainingCycleListing cycles anchor)), List.Mem input (ReducibleFlow.Formal.remainingCycleListing cycles
    anchor).elements := by sorry
theorem publication_final_population_remainingCycleListing_nodup : ∀ {I : Type u} (cycles : ReducibleFlow.Formal.FiniteListing I) (anchor : I),
    (ReducibleFlow.Formal.remainingCycleListing cycles anchor).elements.Nodup := by sorry
theorem publication_final_population_returnFixedValidHeaderListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (E : V → V → Prop) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.returnFixedValidHeaderListing vertices
    permutation E)), List.Mem input (ReducibleFlow.Formal.returnFixedValidHeaderListing vertices permutation E).elements := by sorry
theorem publication_final_population_returnFixedValidHeaderListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (E : V → V → Prop), (ReducibleFlow.Formal.returnFixedValidHeaderListing vertices permutation E).elements.Nodup := by sorry
theorem publication_final_population_rootedGraphFamilyListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (family : (V → V → Prop) → Prop) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.rootedGraphFamilyListing vertices family)), List.Mem input
    (ReducibleFlow.Formal.rootedGraphFamilyListing vertices family).elements := by sorry
theorem publication_final_population_rootedGraphFamilyListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (family : (V → V → Prop) → Prop),
    (ReducibleFlow.Formal.rootedGraphFamilyListing vertices family).elements.Nodup := by sorry
theorem publication_final_population_selfcoreChainOrdinaryListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h m : V) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.selfcoreChainOrdinaryListing vertices h m)), List.Mem input
    (ReducibleFlow.Formal.selfcoreChainOrdinaryListing vertices h m).elements := by sorry
theorem publication_final_population_selfcoreChainOrdinaryListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h m : V),
    (ReducibleFlow.Formal.selfcoreChainOrdinaryListing vertices h m).elements.Nodup := by sorry
theorem publication_final_population_strongRootedGraphListing_complete : ∀ {V : Type u} (listing : ReducibleFlow.Formal.FiniteListing V) (h : V) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.strongRootedGraphListing listing h)), List.Mem input (ReducibleFlow.Formal.strongRootedGraphListing
    listing h).elements := by sorry
theorem publication_final_population_strongRootedGraphListing_nodup : ∀ {V : Type u} (listing : ReducibleFlow.Formal.FiniteListing V) (h : V),
    (ReducibleFlow.Formal.strongRootedGraphListing listing h).elements.Nodup := by sorry
theorem publication_final_population_strongSetInvariantAtomListing_complete : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (loops : Bool) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.strongSetInvariantAtomListing vertices
    permutation loops)), List.Mem input (ReducibleFlow.Formal.strongSetInvariantAtomListing vertices permutation loops).elements := by sorry
theorem publication_final_population_strongSetInvariantAtomListing_nodup : ∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation :
    ReducibleFlow.Formal.LabelIso V V) (loops : Bool), (ReducibleFlow.Formal.strongSetInvariantAtomListing vertices permutation loops).elements.Nodup := by sorry
theorem publication_final_population_validHeaderListing_complete : ∀ {V : Type u} (listing : ReducibleFlow.Formal.FiniteListing V) (E : V → V → Prop) (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.validHeaderListing listing E)), List.Mem input (ReducibleFlow.Formal.validHeaderListing listing
    E).elements := by sorry
theorem publication_final_population_validHeaderListing_nodup : ∀ {V : Type u} (listing : ReducibleFlow.Formal.FiniteListing V) (E : V → V → Prop),
    (ReducibleFlow.Formal.validHeaderListing listing E).elements.Nodup := by sorry
theorem publication_final_source_value_ElectionOriginalElevenGraphResidual :
∀ {U : Type} (network : Fin 2 ⊕ U → Fin 2 ⊕ U → Prop) (residual : ReducibleFlow.Formal.ElectionOriginalElevenResidual),
  ReducibleFlow.Formal.ElectionOriginalElevenGraphResidual network residual = (
  ElectionOriginalElevenResidualQueriesMatch
    (electionOriginalNetworkClosureTag (electionOriginalActualClosureSignature network (Sum.inl 0) (Sum.inl 1)))
    (electionOriginalElevenGraphSeriesBit network)
    (decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (electionOriginalOppositeDirectedPrefix network (Sum.inl 0)) none (some (Sum.inl 1)) true true)))
    (decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (electionOriginalBareEdgePrefix 0 network (Sum.inl 0)) none (some (Sum.inl 1)) true true)))
    (decide (∃ forward backward : Bool,(forward=true ∨ backward=true) ∧
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
        (electionOriginalBareEdgePrefix 2 network (Sum.inl 0)) none (some (Sum.inl 1)) forward backward))) residual
) := by sorry
theorem publication_final_source_value_ElectionPhysicalLastTerminalSeparator :
∀ {U : Type} (edges : Fin 2 ⊕ U → Fin 2 ⊕ U → Prop) (joint : U),
  ReducibleFlow.Formal.ElectionPhysicalLastTerminalSeparator edges joint = (
  ElectionPhysicalTerminalSeparator edges joint ∧
    ∀ other,ElectionPhysicalTerminalSeparator edges other →
      Dominates (UndirectedSupport edges) (Sum.inl 0) (Sum.inr other) (Sum.inr joint)
) := by sorry
theorem publication_final_source_value_ElectionPhysicalTerminalSeparator :
∀ {U : Type} (edges : Fin 2 ⊕ U → Fin 2 ⊕ U → Prop) (joint : U),
  ReducibleFlow.Formal.ElectionPhysicalTerminalSeparator edges joint = (
  ¬ Reach (deleteVertex (UndirectedSupport edges) (Sum.inr joint)) (Sum.inl 0) (Sum.inl 1)
) := by sorry
theorem publication_final_source_value_ElectionPhysicalTwoTerminalDomain :
∀ {U : Type} (edges : Fin 2 ⊕ U → Fin 2 ⊕ U → Prop),
  ReducibleFlow.Formal.ElectionPhysicalTwoTerminalDomain edges = (
  Loopless edges ∧
  RobustSupport (electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) true true) (fun _ => True) ∧
  NoK4Minor (UndirectedSupport (electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) true true))
) := by sorry
theorem publication_final_source_value_ElectionSPActualNonemptyParallelBranch :
∀ {U : Type} (G : Fin 2 ⊕ U → Fin 2 ⊕ U → Prop),
  ReducibleFlow.Formal.ElectionSPActualNonemptyParallelBranch G = (
  ElectionPhysicalTwoTerminalDomain G ∧ Nonempty U ∧ Strong (electionPhysicalParallelInterior G) ∧
    ¬G (Sum.inl 0) (Sum.inl 1) ∧ ¬G (Sum.inl 1) (Sum.inl 0)
) := by sorry
theorem publication_final_source_value_electionOriginalBidirectedPrefixSurvival :
∀ (state : ReducibleFlow.Formal.ElectionOriginalBlockFiniteState),
  ReducibleFlow.Formal.electionOriginalBidirectedPrefixSurvival state = (
  decide (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBarePrefixNative 2 state))≠0)
) := by sorry
theorem publication_final_source_value_electionOriginalMirrorOneWayPrefixPromotion :
∀ (state : ReducibleFlow.Formal.ElectionOriginalBlockFiniteState),
  ReducibleFlow.Formal.electionOriginalMirrorOneWayPrefixPromotion state = (
  decide (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBarePrefixNative 0 state))=12)
) := by sorry
theorem publication_final_source_value_electionOriginalOneWayPrefixPromotion :
∀ (state : ReducibleFlow.Formal.ElectionOriginalBlockFiniteState),
  ReducibleFlow.Formal.electionOriginalOneWayPrefixPromotion state = (
  decide (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBarePrefixNative 1 state))=10)
) := by sorry
theorem publication_final_source_value_electionT2NumericReturnedGammaSomeCensus_positive :
∀ (word : List (Nat × List Nat)),
  ∀ (positive : ∀ i : Fin word.length, 0 < (word[i.val]'i.isLt).fst),
ReducibleFlow.Formal.electionT2NumericReturnedGammaSomeCensus word = electionT2CycleProfileGammaSomeCensus (finListing word.length)
                (fun i => (word[i.val]'i.isLt).fst) positive (fun i => (word[i.val]'i.isLt).snd) := by sorry
theorem publication_final_source_value_electionT2NumericReturnedGammaSomeCensus_negative :
∀ (word : List (Nat × List Nat)),
  ∀ (absent : ¬ (∀ i : Fin word.length, 0 < (word[i.val]'i.isLt).fst)),
ReducibleFlow.Formal.electionT2NumericReturnedGammaSomeCensus word = 0 := by sorry
theorem publication_final_source_value_markedTowerFiniteAncestorChosenChildFullExitTag :
∀ (state : ReducibleFlow.Formal.MarkedStrongState) (d : Nat)
  (ancestor : ReducibleFlow.Formal.TowerPhysicalAncestorFrame state (d + 1)) (positive : 0 < d) (fuel : Nat)
  (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
  (node :
    { node //
      ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveNodeCompatible fuel
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
        (Option.some Option.none) node })
  (graph :
    ReducibleFlow.Formal.markedTowerPhysicalTreeRelation
        (ReducibleFlow.Formal.markedTowerFiniteNativePhysicalContentsDecode fuel
          (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
          (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
          (Option.some Option.none)
          (ReducibleFlow.Formal.markedTowerFiniteNativeRecursiveNodePhysicalContents fuel
            (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
            (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
            (Option.some Option.none) node.val)) =
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)
  (fat :
    ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame
      (ReducibleFlow.Formal.markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame))
  (a :
    ReducibleFlow.Formal.MarkedTowerFiniteReturnedShooters fuel
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks node.val.snd.snd
      (ReducibleFlow.Formal.markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat),
  ReducibleFlow.Formal.markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node graph fat
  a = (
  Classical.choose (marked_tower_finite_ancestor_ENTIRE_actual_shooter_minimum_tag_exists state d ancestor positive fuel frame node graph fat a)
) := by sorry
theorem publication_final_source_value_markedTowerFiniteAncestorChosenChildRoutedSources :
∀ (state : ReducibleFlow.Formal.MarkedStrongState) (d : Nat)
  (ancestor : ReducibleFlow.Formal.TowerPhysicalAncestorFrame state (d + 1)) (positive : 0 < d) (fuel : Nat)
  (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
  (node :
    { node //
      ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveNodeCompatible fuel
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
        (Option.some Option.none) node })
  (graph :
    ReducibleFlow.Formal.markedTowerPhysicalTreeRelation
        (ReducibleFlow.Formal.markedTowerFiniteNativePhysicalContentsDecode fuel
          (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
          (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
          (Option.some Option.none)
          (ReducibleFlow.Formal.markedTowerFiniteNativeRecursiveNodePhysicalContents fuel
            (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
            (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
            (Option.some Option.none) node.val)) =
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)
  (fat :
    ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame
      (ReducibleFlow.Formal.markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)),
  ReducibleFlow.Formal.markedTowerFiniteAncestorChosenChildRoutedSources state d ancestor positive fuel frame node graph
  fat = (
  by
    dsimp only
    refine ⟨((markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node).snd.snd
        (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame),
      markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node graph fat),?_⟩
    intro a
    exact marked_tower_finite_ancestor_ENTIRE_actual_shooter_tag_inherited state d ancestor positive fuel frame node graph fat a
) := by sorry
theorem publication_final_source_value_markedTowerFiniteAncestorNodeCellLabels :
∀ (state : ReducibleFlow.Formal.MarkedStrongState) (d : Nat)
  (ancestor : ReducibleFlow.Formal.TowerPhysicalAncestorFrame state (d + 1)) (positive : 0 < d) (fuel : Nat)
  (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
  (node :
    { node //
      ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveNodeCompatible fuel
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
        (Option.some Option.none) node })
  (graph :
    ReducibleFlow.Formal.markedTowerPhysicalTreeRelation
        (ReducibleFlow.Formal.markedTowerFiniteNativePhysicalContentsDecode fuel
          (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
          (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
          (Option.some Option.none)
          (ReducibleFlow.Formal.markedTowerFiniteNativeRecursiveNodePhysicalContents fuel
            (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
            (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
            (Option.some Option.none) node.val)) =
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation),
  ∀ (a : {a : state.carrier // ancestor.region (d+1) a}),
((ReducibleFlow.Formal.markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph).forward a).val = some (towerAncestorParentSource state d ancestor a) := by sorry
theorem publication_final_source_value_markedTowerFiniteAncestorNodeChildSlot :
∀ (state : ReducibleFlow.Formal.MarkedStrongState) (d : Nat)
  (ancestor : ReducibleFlow.Formal.TowerPhysicalAncestorFrame state (d + 1)) (positive : 0 < d)
  (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier),
  ∀ (bound : d < d+1),
ReducibleFlow.Formal.markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame = frame.owner (some ⟨ancestor.representative d,(ancestor.proper d bound).1⟩) := by sorry
theorem publication_final_source_value_markedTowerFiniteAncestorNodeInheritedProfile :
∀ (state : ReducibleFlow.Formal.MarkedStrongState) (d : Nat)
  (ancestor : ReducibleFlow.Formal.TowerPhysicalAncestorFrame state (d + 1)) (positive : 0 < d) (fuel : Nat)
  (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
  (node :
    { node //
      ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveNodeCompatible fuel
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
        (Option.some Option.none) node }),
  ReducibleFlow.Formal.markedTowerFiniteAncestorNodeInheritedProfile state d ancestor positive fuel frame node = (
  let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
  markedTowerFiniteReturnedInheritedPhysicalProfile fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) contents.fst contents.snd.fst.val
    (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)
    (contents.snd.snd (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame))
) := by sorry
theorem publication_final_source_value_markedTowerFiniteAncestorNodeLiftContents :
∀ (state : ReducibleFlow.Formal.MarkedStrongState) (d : Nat)
  (ancestor : ReducibleFlow.Formal.TowerPhysicalAncestorFrame state (d + 1)) (positive : 0 < d) (fuel : Nat)
  (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
  (node :
    { node //
      ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveNodeCompatible fuel
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
        (Option.some Option.none) node }),
  ReducibleFlow.Formal.markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node = (
  (markedTowerFiniteReturnedLiftContentsLabels fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header node.property.1).forward node
) := by sorry
theorem publication_final_source_value_markedTowerFiniteAncestorNodeMinimum :
∀ (state : ReducibleFlow.Formal.MarkedStrongState) (d : Nat)
  (ancestor : ReducibleFlow.Formal.TowerPhysicalAncestorFrame state (d + 1)) (positive : 0 < d) (fuel : Nat)
  (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
  (node :
    { node //
      ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveNodeCompatible fuel
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
        (Option.some Option.none) node })
  (graph :
    ReducibleFlow.Formal.markedTowerPhysicalTreeRelation
        (ReducibleFlow.Formal.markedTowerFiniteNativePhysicalContentsDecode fuel
          (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
          (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
          (Option.some Option.none)
          (ReducibleFlow.Formal.markedTowerFiniteNativeRecursiveNodePhysicalContents fuel
            (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
            (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
            (Option.some Option.none) node.val)) =
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)
  (a :
    ReducibleFlow.Formal.SelfcoreTowerCell frame.owner
      (ReducibleFlow.Formal.markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)),
  ReducibleFlow.Formal.markedTowerFiniteAncestorNodeMinimum state d ancestor positive fuel frame node graph a = (
  towerPhysicalMinimumExit state ancestor ((markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph).backward a).val
) := by sorry
theorem publication_final_source_value_markedTowerFiniteCompatibleRecursiveNodeDecode :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C) (header : C) (marks : C → Prop)
  (ret : Option C)
  (node : ReducibleFlow.Formal.MarkedTowerFiniteCompatibleRecursiveNodes fuel vertices header marks ret),
  ReducibleFlow.Formal.markedTowerFiniteCompatibleRecursiveNodeDecode fuel vertices header marks ret node = (
  markedTowerFiniteNativePhysicalContentsDecode fuel vertices (markedTowerFiniteEntryShapeFrame vertices node.fst.val) marks ret
    (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices (markedTowerFiniteEntryShapeFrame vertices node.fst.val) marks ret node.snd.val)
) := by sorry
theorem publication_final_source_value_markedTowerFiniteIndependentNativeToOriginal :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C) (header : C) (marks : C → Prop)
  (finite : ReducibleFlow.Formal.MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks Option.none),
  (ReducibleFlow.Formal.markedTowerFiniteIndependentNativeToOriginal fuel vertices header marks finite).val.val = markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel vertices finite.val) := by sorry
theorem publication_final_source_value_markedTowerFiniteNativePhysicalContentsDecode :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (contents : ReducibleFlow.Formal.MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks ret),
  ReducibleFlow.Formal.markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret contents = (
  markedTowerPhysicalNativeContentsCode frame marks (ret.map frame.owner)
    ⟨contents.fst,contents.snd.1,fun q => markedTowerFinitePhysicalCodesDecode fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))) (contents.snd.2 q)⟩
) := by sorry
theorem publication_final_source_value_markedTowerFiniteNativeRecursiveNodeChildren :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (node : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret)
  (q : frame.quotient) (fat : ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame q),
  ReducibleFlow.Formal.markedTowerFiniteNativeRecursiveNodeChildren fuel vertices frame marks ret node q fat = markedTowerFiniteRootDecodedChildren fuel vertices frame marks node.snd.2 q fat := by sorry
theorem publication_final_source_value_markedTowerFiniteOriginalToIndependentNative :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C) (header : C) (marks : C → Prop)
  (graph : ReducibleFlow.Formal.MarkedTowerFiniteOriginalJointCoreGraphs C header marks),
  ReducibleFlow.Formal.markedTowerFiniteOriginalToIndependentNative vertices header marks graph = (
  Classical.choose (marked_tower_finite_original_ENTIRE_independent_native_exists vertices header marks graph)
) := by sorry
theorem publication_final_source_value_markedTowerFiniteReturnedCoveredRowsCellLabels :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks),
  ∀ (rows : {rows : MarkedTowerFiniteReturnedSourceRows frame marks ret outer //
              MarkedTowerFiniteReturnedSourceCoverage fuel vertices frame marks ret outer children rows})
              (q : frame.quotient),
((ReducibleFlow.Formal.markedTowerFiniteReturnedCoveredRowsCellLabels fuel vertices frame marks ret outer children).forward rows q).val = (rows.val q).val := by sorry
theorem publication_final_source_value_markedTowerFiniteReturnedFatCellSplitLabels :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
  (q : frame.quotient) (fat : ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame q),
  ∀ (sources : MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q),
((ReducibleFlow.Formal.markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat).forward sources).val =
              ((fun a => ∃ r : MarkedTowerFiniteReturnedSourceTargets frame marks ret outer q,
                ret.map frame.owner=some r.val ∧ sources.val a.val r),
               (fun a r => sources.val a.val ⟨r.val,r.property.2⟩)) := by sorry
theorem publication_final_source_value_markedTowerFiniteReturnedInheritedPhysicalProfile :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
  (q : frame.quotient)
  (sources : ReducibleFlow.Formal.MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q)
  (a : ReducibleFlow.Formal.SelfcoreTowerCell frame.owner q),
  ReducibleFlow.Formal.markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices frame marks ret outer children q
  sources a = (
  ∃ r : MarkedTowerFiniteReturnedSourceTargets frame marks ret outer q,
    ret.map frame.owner=some r.val ∧ sources.val a r
) := by sorry
theorem publication_final_source_value_markedTowerFiniteReturnedLiftContentsLabels :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C) (header : C)
  (root : frame.entry frame.root = header),
  ∀ (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
                MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node})
              (native : MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks node.val.snd.2)
              (covered : MarkedTowerFiniteReturnedSourceCoverage fuel vertices frame marks ret node.val.fst node.val.snd.2
                ((markedTowerFiniteReturnedSourceRowsLabels frame marks ret node.val.fst).forward node.val.snd.1)),
(ReducibleFlow.Formal.markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).forward node =
              ⟨node.val.fst,⟨node.val.snd.2,native⟩,
                (markedTowerFiniteReturnedCoveredRowsCellLabels fuel vertices frame marks ret node.val.fst node.val.snd.2).forward
                  ⟨(markedTowerFiniteReturnedSourceRowsLabels frame marks ret node.val.fst).forward node.val.snd.1,covered⟩⟩ := by sorry
theorem publication_final_source_value_markedTowerFiniteRoutedCellDataToSplit :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
  (q : frame.quotient) (fat : ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame q) (depth : Nat)
  (data :
    ReducibleFlow.Formal.MarkedTowerRoutedShooterData
      (ReducibleFlow.Formal.markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
      (ReducibleFlow.Formal.markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
      (ReducibleFlow.Formal.levelActualReturnShot outer.val (Option.map frame.owner ret) q)),
  ReducibleFlow.Formal.markedTowerFiniteRoutedCellDataToSplit fuel vertices frame marks ret outer children q fat depth
  data = (
  ⟨(fun a => data.val.1 a≠Fin.last depth,data.val.2),data.property.1,data.property.2.1,
    fun a mandatory => data.property.2.2 a (Classical.not_not.mp mandatory)⟩
) := by sorry
theorem publication_final_source_value_markedTowerFiniteRoutedCellSourcePlacementLabels :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
  (q : frame.quotient) (fat : ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame q) (depth : Nat),
  ReducibleFlow.Formal.markedTowerFiniteRoutedCellSourcePlacementLabels fuel vertices frame marks ret outer children q fat
  depth = (
  (markedTowerFiniteRoutedCellSourcesDataLabels fuel vertices frame marks ret outer children q fat depth).trans
    (markedTowerRoutedShooterDataPlacementLabels (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
      (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q))
) := by sorry
theorem publication_final_source_value_markedTowerFiniteRoutedCellSourcesDataLabels :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
  (q : frame.quotient) (fat : ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame q) (depth : Nat),
  ∀ (source : MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q fat depth),
((ReducibleFlow.Formal.markedTowerFiniteRoutedCellSourcesDataLabels fuel vertices frame marks ret outer children q fat
  depth).forward source).val =
              (source.val.2,((markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat).forward source.val.1).val.2) := by sorry
theorem publication_final_source_value_markedTowerOriginalAncestorFiniteRecursiveRecovery :
∀ (state : ReducibleFlow.Formal.MarkedStrongState) (loopless : ReducibleFlow.Formal.Loopless state.relation)
  (accepted : state.AllMarksValid ∧ ReducibleFlow.Formal.CoreSelfcoreShape state) (d : Nat)
  (ancestor : ReducibleFlow.Formal.TowerPhysicalAncestorFrame state (d + 1)) (positive : 0 < d),
  ReducibleFlow.Formal.markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive = (
  Classical.choose (marked_tower_original_ENTIRE_ALL_returned_nodes_finite_recursive_native_coverage
    state loopless accepted (markedTowerOriginalAncestorNode state d ancestor positive))
) := by sorry
theorem publication_final_source_value_markedTowerPhysicalAssignedOwner :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
  (assigned : ReducibleFlow.Formal.MarkedTowerPhysicalOwnerAssignments vertices frame marks) (a : C),
  ReducibleFlow.Formal.markedTowerPhysicalAssignedOwner vertices frame marks assigned a = (
  if same : a=frame.entry frame.root then frame.root
  else (assigned (decide (marks a))).val ⟨a,same,rfl⟩
) := by sorry
theorem publication_final_source_value_markedTowerPhysicalChoicesToLabels :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
  (choices : ReducibleFlow.Formal.MarkedTowerPhysicalLabelChoices vertices frame marks),
  ∀ (a : C),
(ReducibleFlow.Formal.markedTowerPhysicalChoicesToLabels vertices frame marks choices).owner a = markedTowerPhysicalAssignedOwner vertices frame marks choices.fst a := by sorry
theorem publication_final_source_value_markedTowerPhysicalChoicesToLabels_proper :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
  (choices : ReducibleFlow.Formal.MarkedTowerPhysicalLabelChoices vertices frame marks),
  ∀ (q : frame.quotient) (proper : q ≠ frame.root),
(ReducibleFlow.Formal.markedTowerPhysicalChoicesToLabels vertices frame marks choices).entry q = (choices.snd ⟨q,proper⟩).val.val := by sorry
theorem publication_final_source_value_markedTowerPhysicalChoicesToLabels_root :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
  (choices : ReducibleFlow.Formal.MarkedTowerPhysicalLabelChoices vertices frame marks),
  (ReducibleFlow.Formal.markedTowerPhysicalChoicesToLabels vertices frame marks choices).entry frame.root = frame.entry frame.root := by sorry
theorem publication_final_source_value_markedTowerPhysicalLabelAllocationChoicesIso :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop),
  ReducibleFlow.Formal.markedTowerPhysicalLabelAllocationChoicesIso vertices frame marks = (
  {
    forward := markedTowerPhysicalLabelsToChoices vertices frame marks
    backward := markedTowerPhysicalChoicesToLabels vertices frame marks
    left_inverse := marked_tower_physical_labels_choices_ENTIRE_left_inverse vertices frame marks
    right_inverse := marked_tower_physical_labels_choices_ENTIRE_right_inverse vertices frame marks
  }
) := by sorry
theorem publication_final_source_value_markedTowerPhysicalLabelsToChoices :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
  (allocation : ReducibleFlow.Formal.MarkedTowerPhysicalLabelAllocation vertices frame marks),
  ReducibleFlow.Formal.markedTowerPhysicalLabelsToChoices vertices frame marks allocation = (
  by
   let assigned : MarkedTowerPhysicalOwnerAssignments vertices frame marks :=
     fun color => ⟨fun a => allocation.owner a.val,allocation.populations color⟩
   refine ⟨assigned,fun q => ⟨⟨allocation.entry q.val,?_,allocation.entryColor q.val q.property⟩,allocation.entryIn q.val⟩⟩
   intro same
   exact q.property ((allocation.entryIn q.val).symm.trans ((congrArg allocation.owner same).trans allocation.headerOwner))
) := by sorry
theorem publication_final_source_value_MarkedTowerFiniteNativeRecursiveNodeCompatible :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (header : C) (marks : C → Prop) (ret : Option C)
  (node : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret),
  ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node = (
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
) := by sorry
theorem publication_final_source_value_MarkedTowerFiniteReturnedSourceCoverage :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
  (rows : ReducibleFlow.Formal.MarkedTowerFiniteReturnedSourceRows frame marks ret outer),
  ReducibleFlow.Formal.MarkedTowerFiniteReturnedSourceCoverage fuel vertices frame marks ret outer children rows = (
  ∀ q fat a,(∃ r,(rows q).val a r) ↔
    markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none
) := by sorry
theorem publication_final_source_value_MarkedTowerFiniteRootChildrenSpec :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks),
  ReducibleFlow.Formal.MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children = (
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
) := by sorry
theorem publication_final_source_value_EquivariantCoverTagOrbitKernel :
∀ {V : Type u} {W : Type w} (vertices : ReducibleFlow.Formal.FiniteListing V)
  (heads : ReducibleFlow.Formal.FiniteListing W) (first : ReducibleFlow.Formal.LabelIso V V)
  (second : ReducibleFlow.Formal.LabelIso W W) (tag : V → W)
  (commutes : ∀ (vertex : V), tag (first.forward vertex) = second.forward (tag vertex))
  (required : ReducibleFlow.Formal.InvariantPredicate second),
  ReducibleFlow.Formal.EquivariantCoverTagOrbitKernel vertices heads first second tag commutes required = (
  by
   classical
   let tails := quotientListing vertices (permutationOrbitSetoid first)
   let classes := quotientListing heads (permutationOrbitSetoid second)
   let orbitTag := equivariantOrbitMap first second tag commutes
   let needed := (invariantPredicateOrbitLabels second).forward required
   exact (classes.elements.map (fun c =>
     if needed c then 2 ^ (tagFiberListing tails orbitTag c).elements.length - 1
     else 2 ^ (tagFiberListing tails orbitTag c).elements.length)).prod
) := by sorry
theorem publication_final_source_value_PermutationOrbitCrossKernel :
∀ {V : Type u} {W : Type w} (left : ReducibleFlow.Formal.FiniteListing V) (right : ReducibleFlow.Formal.FiniteListing W)
  (first : ReducibleFlow.Formal.LabelIso V V) (second : ReducibleFlow.Formal.LabelIso W W),
  ReducibleFlow.Formal.PermutationOrbitCrossKernel left right first second = (
  CycleEdgeKernel (permutationOrbitListing left first) (permutationOrbitListing right second)
    (PermutationOrbitLength left first) (PermutationOrbitLength right second)
) := by sorry
theorem publication_final_source_value_colorPopulationVectorCoefficient :
∀ {V : Type u} {I : Type w} (vertices : ReducibleFlow.Formal.FiniteListing V)
  (classes : ReducibleFlow.Formal.FiniteListing I) (counts : ReducibleFlow.Formal.ColorPopulationVector vertices I),
  ReducibleFlow.Formal.colorPopulationVectorCoefficient vertices classes counts = (
  if ∃ tag : V → I, colorPopulationVector vertices tag = counts then
    Factorial vertices.elements.length / (classes.elements.map (fun i => Factorial (counts i).val)).prod
  else 0
) := by sorry
theorem publication_final_source_value_electionAVOriginalUnmarkedStrongGraphOrbitCount :
∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V),
  ReducibleFlow.Formal.electionAVOriginalUnmarkedStrongGraphOrbitCount vertices = (
  (groupActionOrbitListing (electionAVOriginalUnmarkedStrongGraphAction vertices) (rootSubsetGraphListing vertices (fun _=>True))).elements.length
) := by sorry
theorem publication_final_source_value_electionActualSourceCrossExponent :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {permutation : ReducibleFlow.Formal.LabelIso V V}
  (partition : ReducibleFlow.Formal.EquivariantSetPartition permutation)
  (selected :
    ReducibleFlow.Formal.InvariantPredicate (ReducibleFlow.Formal.equivariantPartitionBlockPermutation partition)),
  ReducibleFlow.Formal.electionActualSourceCrossExponent vertices partition selected = (
  let tailSelection := electionSourceTailSelection partition selected
  let selectedTails := subtypeListing vertices tailSelection.val
  let remainingHeads := subtypeListing (quotientListing vertices partition.val) (fun C => ¬ selected.val C)
  let selectedPermutation := invariantSubsetPermutation permutation tailSelection
  let remainingPermutation := invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
    (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) selected)
  PermutationOrbitCrossKernel selectedTails remainingHeads selectedPermutation remainingPermutation
) := by sorry
theorem publication_final_source_value_electionRMTAllPhaseOwnerHistogramMultinomialFactor :
∀ {U W : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (targets : ReducibleFlow.Formal.FiniteListing W)
  (source : ReducibleFlow.Formal.LabelIso U U) (target : ReducibleFlow.Formal.LabelIso W W)
  (matrix : ReducibleFlow.Formal.ElectionSPActualOwnerHistogramMatrix vertices source target),
  ReducibleFlow.Formal.electionRMTAllPhaseOwnerHistogramMultinomialFactor vertices targets source target matrix = (
  ((finListing (vertices.elements.length+1)).elements.map (fun length =>
    colorPopulationVectorCoefficient
      (tagFiberListing (permutationOrbitListing vertices source) (electionSPActualOwnerHistogramLengthTag vertices source) length)
      (permutationOrbitListing targets target) (matrix length) *
    ((permutationOrbitListing targets target).elements.map (fun color =>
      electionRMTAllPhaseOwnerDivisorCoefficient targets target length.val color ^ (matrix length color).val)).prod)).prod
) := by sorry
theorem publication_final_source_value_electionRMTMarkedMPartitionPortCount :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (partition : Setoid U) (forward backward : Bool),
  ReducibleFlow.Formal.electionRMTMarkedMPartitionPortCount vertices partition forward backward = (
  (quotientListing vertices partition).elements.length+(if forward=true ∨ backward=true then 1 else 0)
) := by sorry
theorem publication_final_source_value_electionSPOrdinaryOwnerHistogramMultinomial :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation : ReducibleFlow.Formal.LabelIso U U)
  {n : Nat} (joints : ReducibleFlow.Formal.ElectionSPOrdinaryFixedJointTuple permutation n)
  (matrix : ReducibleFlow.Formal.ElectionSPOrdinaryOwnerHistogram vertices permutation joints),
  ReducibleFlow.Formal.electionSPOrdinaryOwnerHistogramMultinomial vertices permutation joints matrix = (
  ((finListing ((electionSPOrdinaryRemainingListing vertices joints).elements.length+1)).elements.map (fun length =>
    colorPopulationVectorCoefficient
      (tagFiberListing (electionSPOrdinaryOwnerOrbitListing vertices permutation joints) (electionSPOrdinaryOwnerLengthTag vertices permutation joints) length)
      (finListing (n+1)) (matrix length))).prod
) := by sorry
theorem publication_final_source_value_electionSPReflectedHistogramMultinomialPhaseFactor :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (source : ReducibleFlow.Formal.LabelIso U U) (m : Nat)
  (matrix :
    ReducibleFlow.Formal.ElectionSPActualOwnerHistogramMatrix vertices source
      (ReducibleFlow.Formal.electionSPFlatPositionAction Bool.true m)),
  ReducibleFlow.Formal.electionSPReflectedHistogramMultinomialPhaseFactor vertices source m matrix = (
  ((finListing (vertices.elements.length+1)).elements.map (fun length =>
    colorPopulationVectorCoefficient
      (tagFiberListing (permutationOrbitListing vertices source) (electionSPActualOwnerHistogramLengthTag vertices source) length)
      (permutationOrbitListing (finListing m) (electionSPFlatPositionAction true m)) (matrix length) *
    ((permutationOrbitListing (finListing m) (electionSPFlatPositionAction true m)).elements.map (fun color =>
      electionSPReflectedHistogramPhaseCoefficient m length.val color ^ (matrix length color).val)).prod)).prod
) := by sorry
theorem publication_final_source_value_electionSplitPhysicalCrossExponent :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (selected : ReducibleFlow.Formal.InvariantPredicate permutation)
  (remaining :
    ReducibleFlow.Formal.EquivariantSetPartition
      (ReducibleFlow.Formal.invariantSubsetPermutation permutation
        (ReducibleFlow.Formal.complementInvariantPredicate permutation selected))),
  ReducibleFlow.Formal.electionSplitPhysicalCrossExponent vertices permutation selected remaining = (
  OrbitInventoryEdgeKernel (subtypeListing vertices selected.val).elements.length
    (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length
    (PermutationOrbitInventory (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
    (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val v)) remaining)
) := by sorry
theorem publication_final_source_value_electionT2EqFixedOptionalOrbitKernel :
∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (selected : V → Prop) (selectedAction : ∀ (v : V), selected v ↔ selected (permutation.forward v))
  (forest : ReducibleFlow.Formal.ElectionT2EqParentForest permutation selected)
  (allowed : ReducibleFlow.Formal.InvariantPredicate permutation)
  (quotient : ReducibleFlow.Formal.ForestRoot forest.val → ReducibleFlow.Formal.ForestRoot forest.val → Prop)
  (quotientAction :
    ReducibleFlow.Formal.PermutationInvariant
      (ReducibleFlow.Formal.electionT2EqActualForestRootAction permutation selected selectedAction forest.val)
      quotient),
  ReducibleFlow.Formal.electionT2EqFixedOptionalOrbitKernel vertices permutation selected selectedAction forest allowed
  quotient quotientAction = (
  EquivariantCoverTagOrbitKernel (optionalQuotientSlotListing vertices (resolveForestOwners forest.val vertices) allowed.val quotient)
    (optionalQuotientClasses vertices forest.val)
    (electionT2OptionalPhysicalSlotAction vertices permutation selected selectedAction forest allowed quotient quotientAction)
    ((electionT2EqActualForestRootAction permutation selected selectedAction forest.val).product
      (electionT2EqActualForestRootAction permutation selected selectedAction forest.val)) optionalQuotientTag
    (election_t2_optional_ENTIRE_original_PHYSICAL_slot_TAG_commutes_with_actual_root_pair_action vertices permutation selected selectedAction forest allowed quotient quotientAction)
    (electionT2OptionalQuotientRequiredPairs permutation selected selectedAction forest quotient quotientAction)
) := by sorry
theorem publication_final_source_value_electionT2EqOriginalOptionalLeafKernelSum :
∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (selected : V → Prop) (selectedAction : ∀ (v : V), selected v ↔ selected (permutation.forward v))
  (forest : ReducibleFlow.Formal.ElectionT2EqParentForest permutation selected),
  ReducibleFlow.Formal.electionT2EqOriginalOptionalLeafKernelSum vertices permutation selected selectedAction forest = (
  ((electionT2EqOriginalFixedSomeStrongListing (subtypeListing vertices (fun v => ¬selected v)) (electionT2EqActualForestRootAction permutation selected selectedAction forest.val)).elements.map (fun quotient =>
    ((predicateCandidates (electionT2ActualLeafOrbitListing vertices permutation selected selectedAction forest).elements).map (fun chosen =>
      AlternatingSign ((electionT2ActualLeafOrbitListing vertices permutation selected selectedAction forest).elements.length-
        selectionSize (electionT2ActualLeafOrbitListing vertices permutation selected selectedAction forest).elements chosen)*
      (electionT2EqFixedOptionalOrbitKernel vertices permutation selected selectedAction forest
        (electionT2LeafChoiceAllowedSources permutation selected selectedAction forest chosen) (quotient.val.val.val) quotient.property : Int))).sum)).sum
) := by sorry
theorem publication_final_source_value_electionT2RootedGammaAllSelectedCensus :
∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (action : ReducibleFlow.Formal.LabelIso V V)
  (gamma : ReducibleFlow.Formal.PermutationOrbit action → List Nat),
  ReducibleFlow.Formal.electionT2RootedGammaAllSelectedCensus vertices action gamma = (
  ((electionT2EqOriginalFixedSelectedSomeStrongListing vertices action (fun _=>True)).elements.map
    (fun graph=>(electionT2RootedGammaCrossingKernel vertices action gamma graph.val : Int))).sum
) := by sorry
theorem publication_final_source_value_electionT2RootedGammaCrossingKernel :
∀ {R : Type} (vertices : ReducibleFlow.Formal.FiniteListing R) (action : ReducibleFlow.Formal.LabelIso R R)
  (gamma : ReducibleFlow.Formal.PermutationOrbit action → List Nat)
  (graph : ReducibleFlow.Formal.ElectionT2EqOriginalFixedSomeStrongGraph action),
  ReducibleFlow.Formal.electionT2RootedGammaCrossingKernel vertices action gamma graph = (
  ((permutationOrbitListing (productListing vertices vertices) (action.product action)).elements.map
    (electionT2RootedGammaCrossingOrbitFactor vertices action gamma graph)).prod
) := by sorry
theorem publication_final_source_value_electionT2RootedGammaSomeCensus :
∀ {R : Type} (vertices : ReducibleFlow.Formal.FiniteListing R) (action : ReducibleFlow.Formal.LabelIso R R)
  (gamma : ReducibleFlow.Formal.PermutationOrbit action → List Nat),
  ReducibleFlow.Formal.electionT2RootedGammaSomeCensus vertices action gamma = (
  ((electionT2EqOriginalFixedSomeStrongListing vertices action).elements.map (fun graph =>
    (electionT2RootedGammaCrossingKernel vertices action gamma graph : Int))).sum
) := by sorry
theorem publication_final_source_value_flatMarkedPermittedPoolSize :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (E : V → V → Prop) (h x : V),
  ReducibleFlow.Formal.flatMarkedPermittedPoolSize vertices E h x = (
  (subtypeListing vertices (fun p => p = h ∨ ¬ Reach (deleteVertex E h) x p)).elements.length
) := by sorry
theorem publication_final_source_value_physicalCoreOwnerWeight :
∀ {V : Type u} {vertices : ReducibleFlow.Formal.FiniteListing V} {h : V} {marks : V → Prop}
  (core : ReducibleFlow.Formal.PhysicalCoreDescriptor vertices h marks)
  (owner : ReducibleFlow.Formal.PhysicalCoreOwner core),
  ReducibleFlow.Formal.physicalCoreOwnerWeight core owner = (
  (core.state.vertices.elements.map (fun q =>
    StrongRootNumber (inflationPhysicalCellListing (physicalCoreOwnerFrame core owner) q).elements.length *
    (2 ^ (inflationPhysicalCellListing (physicalCoreOwnerFrame core owner) q).elements.length - 1) ^
      graphOutDegree core.state.vertices core.state.relation q)).prod
) := by sorry
end PublicationFinalLayerDP

theorem publication_value_twoHeaderGraphMass (vertices : FiniteListing V) (capacity : V → Nat) (a b : V) : twoHeaderGraphMass vertices capacity a b = (
    ((twoHeaderStrongGraphListing vertices a b).elements.map (fun graph => graphMassWeight vertices capacity graph.val)).sum ) := by sorry

theorem publication_value_twoRootTerminalMass (vertices : FiniteListing V) (capacity : V → Nat) (a b : V) : twoRootTerminalMass vertices capacity a b = (
    ((twoRootTerminalGraphListing vertices a b).elements.map (fun graph => graphMassWeight vertices capacity graph.val)).sum ) := by sorry

theorem publication_value_fixedRootUnsignedMassFactor (vertices : FiniteListing V) (mass : V → Nat) (allowed : V → Prop) (root : V) : fixedRootUnsignedMassFactor vertices mass
    allowed root = ( if vertices.elements.length = 1 then 1 else (2 ^ mass root - 1) * (((subtypeListing vertices allowed).elements.map (fun v => 2 ^ mass v.val - 1)).sum ^
    (vertices.elements.length - 2)) * 2 ^ (retainedBlockTotalMass vertices mass allowed - mass root) ) := by sorry

theorem publication_value_fixedRootSignedMassFactor (vertices : FiniteListing V) (mass : V → Nat) (allowed : V → Prop) (root : V) : fixedRootSignedMassFactor vertices mass allowed
    root = ( if allowed root then AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) * (fixedRootUnsignedMassFactor vertices mass allowed root :
    Int) else 0 ) := by sorry

theorem publication_value_fixedRootMassKernel (vertices : FiniteListing V) (mass : V → Nat) (root : V) (t : Nat) : fixedRootMassKernel vertices mass root t = ( ((predicateListing
    vertices.elements vertices.complete).elements.map (fun allowed => if retainedBlockTotalMass vertices mass allowed = t then fixedRootSignedMassFactor vertices mass allowed root
    else 0)).sum ) := by sorry

theorem publication_value_publicationProtectedCoefficient (vertices : FiniteListing V) (partition : Setoid V) (mass : V → Nat) (a b : V) (assigned : Quotient partition → Nat) :
    publicationProtectedCoefficient vertices partition mass a b assigned = ( ((quotientListing vertices partition).elements.map (fun block => if block = Quotient.mk partition a
    then fixedRootMassKernel (partitionBlockListing vertices partition (Quotient.mk partition a)) (fun v => mass v.val) ⟨a, rfl⟩ (assigned block) else if block = Quotient.mk
    partition b then fixedRootMassKernel (partitionBlockListing vertices partition (Quotient.mk partition b)) (fun v => mass v.val) ⟨b, rfl⟩ (assigned block) else blockMassKernel
    (partitionBlockListing vertices partition block) (fun v => mass v.val) (assigned block))).prod ) := by sorry

theorem publication_separated_enumeration (vertices : FiniteListing V) (a b : V) : (separatedPartitionListing vertices a b).elements.Nodup ∧ ∀ partition, partition ∈
    (separatedPartitionListing vertices a b).elements := by sorry

section
universe q
variable {R : Type u} {T : Type w} {C : Type u} {F : Type w} {I : Type q} {Targets : I → Type u}
open Classical
theorem publication_value_requiredTargetColumnPolynomial (rows : FiniteListing R) (t : T) (needed : Prop) : requiredTargetColumnPolynomial rows t needed = ( degreeFamilyPolynomial
    (requiredColumnChoiceListing rows needed).elements (fun chosen => targetColumnChoiceDegree rows t chosen.val) ) := by sorry
end
section
universe q
variable {R : Type u} {T : Type w} {C : Type u} {F : Type w} {I : Type q} {Targets : I → Type u}
open Classical
theorem publication_value_levelNonReturnDegree (cones : FiniteListing C) (frees : FiniteListing F) (data : LevelAssemblyData C F) (ret : Option F) (f : F) : levelNonReturnDegree
    cones frees data ret f = ( selectionSize (levelPhysicalNodeListing cones frees ret).elements (fun v => data.freeEdges f v.val) ) := by sorry
end
section
universe q
variable {R : Type u} {T : Type w} {C : Type u} {F : Type w} {I : Type q} {Targets : I → Type u}
open Classical
theorem publication_value_levelExitResolvedDegree (cones : FiniteListing C) (frees : FiniteListing F) (layers : FiniteListing I) (targets : ∀ i, FiniteListing (Targets i)) (data :
    LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) (external : F → ∀ i, Targets i → Prop) (f : F) : levelExitResolvedDegree cones frees layers targets data escape ret
    external f = ( bipartiteOutDegree (sumListing (optionListing (levelPhysicalNodeListing cones frees ret)) (sigmaListing layers targets)) (levelExitResolvedEdges data escape ret
    external) f ) := by sorry
end
section
universe q
variable {R : Type u} {T : Type w} {C : Type u} {F : Type w} {I : Type q} {Targets : I → Type u}
open Classical
theorem publication_value_levelPhysicalNodeListing (cones : FiniteListing C) (frees : FiniteListing F) (ret : Option F) : levelPhysicalNodeListing cones frees ret = (
    subtypeListing (sumListing cones frees) (LevelPhysicalNode ret) ) := by sorry
end
theorem publication_option_elements {A : Type u} (listing : FiniteListing A) : (optionListing listing).elements = none :: listing.elements.map some := by sorry
section
variable {C : Type u} {F : Type w}
theorem publication_physical_cone (ret : Option F) (c : C) : LevelPhysicalNode ret (.inl c) := by sorry
theorem publication_physical_free (ret : Option F) (f : F) : LevelPhysicalNode (C := C) ret (.inr f) ↔ ret ≠ some f := by sorry
end
theorem publication_dagSourceSinkTable_zero (k l : Nat) : dagSourceSinkTable 0 k l = (if k = 0 ∧ l = 0 then 1 else 0) := by sorry
theorem publication_dagSourceSinkTable_step (n : Nat) (k l : Nat) : dagSourceSinkTable (n+1) k l = ( if k = 0 ∨ n + 1 < k ∨ n + 1 < l then 0 else (Binomial (n + 1) k : Int) *
    IntPrefixSum (k + 1) (fun i => IntPrefixSum (n + 1 - k + 1) (fun m => IntPrefixSum (n + 1 - k + 1) (fun s => dagSourceSinkTable (n + 1 - k) m s * ((Binomial k i : Int) *
    refinedShootingKernel (k - i) m (n + 1 - k - m) * (if i + s = l then (1 : Int) else 0))))) ) := by sorry
theorem publication_markedDAGSourceSinkTable_zero (k l d o : Nat) : markedDAGSourceSinkTable 0 k l d o = (0) := by sorry
theorem publication_markedDAGSourceSinkTable_step (n : Nat) (k l d o : Nat) : markedDAGSourceSinkTable (n+1) k l d o = ( if k = 0 ∨ l = 0 ∨ n + 1 < k ∨ n + 1 < l ∨ n + 1 < d ∨ n +
    1 < o ∨ d < o then 0 else if d = 0 then dagSourceSinkTable n (k - 1) (l - 1) else if n + 1 ≤ k then 0 else (Binomial n k : Int) * IntPrefixSum (n + 1 - k + 1) (fun m =>
    IntPrefixSum (n + 1 - k + 1) (fun s => IntPrefixSum (n + 1 - k + 1) (fun e => IntPrefixSum (n + 1 - k + 1) (fun v => markedDAGSourceSinkTable (n + 1 - k) m s e v * IntPrefixSum
    (k + 1) (fun i => (Binomial k i : Int) * IntPrefixSum (k + 1) (fun h => IntPrefixSum (k + 1) (fun j => (if e = 0 → 0 < h then markedShootingKernel (k - i) (m - (if e = 0 then 1
    else 0)) ((n + 1 - k - 1) - (m - (if e = 0 then 1 else 0))) h j else 0) * (if i + s = l ∧ h + e = d ∧ j + v = o then (1 : Int) else 0)))))))) ) := by sorry
section
variable {R : Type u}
theorem publication_polynomial_power_zero (polynomial : DegreePolynomial R) : degreePolynomialPower polynomial 0 = degreePolynomialOne R := by sorry
theorem publication_polynomial_power_succ (polynomial : DegreePolynomial R) (n : Nat) : degreePolynomialPower polynomial (n+1) = degreePolynomialMultiply polynomial
    (degreePolynomialPower polynomial n) := by sorry
end
theorem publication_unit_elements : unitListing.elements = [()] := by sorry
theorem publication_sum_listing_elements {A : Type u} {B : Type w} (first : FiniteListing A) (second : FiniteListing B) : (sumListing first second).elements = first.elements.map
    Sum.inl ++ second.elements.map Sum.inr := by sorry
theorem publication_sigma_listing_elements {A : Type u} {B : A → Type w} (first : FiniteListing A) (second : ∀ a, FiniteListing (B a)) : (sigmaListing first second).elements =
    listSigma first.elements (fun a => (second a).elements) := by sorry
end PublicationInitialUniverses
end ReducibleFlow.Formal
end

