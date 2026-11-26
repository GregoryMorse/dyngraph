module
public import RecursiveLevelSpecification
public import TowerNumericPackages

/-! Ordinary finite-set stock vocabulary. A marked designated entry stays
fixed; an unmarked entry ranges over ALL unmarked labels, exactly as in the
original mixed W convention. Tag-fiber sizes are cardinalities, not listings. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
set_option maxHeartbeats 0

/-- Mutual reachability is the ordinary SCC equivalence relation. -/
theorem closed_tower_scc_equivalence {C : Type} (E : C → C → Prop) : Equivalence (SameSCC E) :=
  ⟨sameSCC_refl E,sameSCC_symm,sameSCC_trans⟩

/-- Projection to deletion-SCCs, with the equivalence obligation explicit. -/
def closedTowerComponentOf {C : Type} (E : C → C → Prop) (vertex : C) :=
  Quotient.mk (⟨SameSCC E,closed_tower_scc_equivalence E⟩ : Setoid C) vertex

/-- Return on the actual deletion-SCC quotient: it is a nonheader, unmarked
component, deleting it leaves a strong quotient, and its sole exit is to
the header component. This is not a sole-exit test on the whole graph. -/
def ClosedTowerQuotientReturn {C : Type} (E : C → C → Prop) (header : C) (marks : C → Prop) (fresh : C) : Prop :=
  let label := closedTowerComponentOf (deleteVertex E header)
  let relation := quotientRelation E label
  label fresh≠label header ∧ (∀ a,marks a → label a≠label fresh) ∧
    Strong (inducedRelation relation (fun v => v≠label fresh)) ∧
      ∀ v,relation (label fresh) v ↔ v=label header

theorem closed_tower_quotient_native {C : Type} (vertices : FiniteListing C) (header : C)
    (marks : C → Prop) (graph : MarkedTowerFiniteOriginalJointCoreGraphs C header marks) (fresh : C) :
    ClosedTowerQuotientReturn graph.val.val header marks fresh ↔
      MarkedLevelNativeReturnSpec (markedTowerFiniteOriginalJointCoreGraphState vertices header marks graph)
        (some (markedLevelLabel (markedTowerFiniteOriginalJointCoreGraphState vertices header marks graph) fresh)) := by
  constructor
  · rintro ⟨different,unmarked,strong,exit⟩
    constructor
    · intro r same
      cases same
      refine ⟨different,?_⟩
      rintro ⟨a,marked,equal⟩
      exact unmarked a marked equal
    · intro r same
      cases same
      exact ⟨strong,exit⟩
  · intro returned
    have proper := returned.proper _ rfl
    have physical := returned.physical _ rfl
    refine ⟨proper.1,?_,physical.1,physical.2⟩
    intro a marked equal
    exact proper.2 ⟨a,marked,equal⟩

/-- All original returned graphs, independently tagged in every ancestor
bin. The complete shooter histogram is a finite-set cardinality. -/
abbrev ClosedTowerTagFiber {C : Type} (_vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :=
  Sigma (fun graph : {graph : TowerGraphs (Option C) (some entry) (markedTowerReturnedPointedCellMarks entry marks) //
      ClosedTowerQuotientReturn graph.val.val (some entry) (markedTowerReturnedPointedCellMarks entry marks) none} =>
    {tag : Option C → Option (Fin (depth+1)) //
      (∀ a,graph.val.val.val a none ↔ tag a≠none) ∧
        ∀ i,Nat.card {a : Option C // tag a=some i}=hist i})

/-- Marked-entry fibers are pointed at the specified label. Unmarked-entry
fibers sum every possible unmarked entry, retaining their multiplicity. -/
abbrev ClosedTowerReturnedStock {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :=
  Sigma (fun chosen : {a : C // if marks entry then a=entry else ¬ marks a} =>
    ClosedTowerTagFiber vertices chosen.val marks depth hist)

/-- Actual nonheader labels of the selected physical color. -/
def closedTowerPoolSize {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (color : Bool) : Nat :=
  Nat.card {a : C // a≠header ∧ decide (marks a)=color}

theorem closed_tower_pool_native {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop) color :
    closedTowerPoolSize vertices header marks color=(markedTowerNumericProperColorPool vertices header marks color).elements.length :=
  listing_nat_card (markedTowerNumericProperColorPool vertices header marks color)

def closedTowerTagLabels {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    LabelIso (ClosedTowerTagFiber vertices entry marks depth hist)
      (MarkedTowerOriginalPointedSignatureFiber vertices entry marks depth hist) := by
  have equalities (data : MarkedTowerOriginalReturnedFullTag (optionListing vertices) (some entry)
      (markedTowerReturnedPointedCellMarks entry marks) none depth) :
      (∀ i, Nat.card {a : Option C // data.snd.val a=some i}=hist i) ↔
      markedTowerOriginalReturnedFullSignature (optionListing vertices) (some entry)
        (markedTowerReturnedPointedCellMarks entry marks) none depth data=hist := by
    have sizes : (fun i => Nat.card {a : Option C // data.snd.val a=some i})=
        markedTowerOriginalReturnedFullSignature (optionListing vertices) (some entry)
          (markedTowerReturnedPointedCellMarks entry marks) none depth data := by
      funext i
      exact listing_nat_card (tagFiberListing (optionListing vertices) data.snd.val (some i))
    rw [← sizes]
    exact ⟨funext,fun same i => congrFun same i⟩
  let toNative : ClosedTowerTagFiber vertices entry marks depth hist →
      MarkedTowerOriginalPointedSignatureFiber vertices entry marks depth hist := fun data =>
    let graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs (optionListing vertices) (some entry)
        (markedTowerReturnedPointedCellMarks entry marks) (some none) :=
      ⟨data.fst.val,(closed_tower_quotient_native (optionListing vertices) (some entry)
        (markedTowerReturnedPointedCellMarks entry marks) data.fst.val none).mp data.fst.property⟩
    let tagged : MarkedTowerOriginalReturnedFullTag (optionListing vertices) (some entry)
        (markedTowerReturnedPointedCellMarks entry marks) none depth :=
      ⟨graph,⟨data.snd.val,data.snd.property.1⟩⟩
    ⟨tagged,(equalities tagged).mp data.snd.property.2⟩
  let fromNative : MarkedTowerOriginalPointedSignatureFiber vertices entry marks depth hist →
      ClosedTowerTagFiber vertices entry marks depth hist := fun data =>
    ⟨⟨data.val.fst.val,(closed_tower_quotient_native (optionListing vertices) (some entry)
      (markedTowerReturnedPointedCellMarks entry marks) data.val.fst.val none).mpr data.val.fst.property⟩,
      ⟨data.val.snd.val,data.val.snd.property,(equalities data.val).mpr data.property⟩⟩
  exact ⟨toNative,fromNative,fun _ => rfl,fun _ => rfl⟩

theorem closed_tower_stock_card {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    Nat.card (ClosedTowerReturnedStock vertices entry marks depth hist)=
      Nat.card (MarkedTowerOriginalMixedEntrySignatureStock vertices entry marks depth hist) := by
  by_cases marked : marks entry
  · have flag : decide (marks entry)=true := decide_eq_true marked
    simp only [MarkedTowerOriginalMixedEntrySignatureStock,flag,ite_true]
    let labels : LabelIso (ClosedTowerReturnedStock vertices entry marks depth hist)
        (MarkedTowerOriginalPointedSignatureFiber vertices entry marks depth hist) := {
      forward := by
        rintro ⟨⟨chosen,condition⟩,data⟩
        have same : chosen=entry := by simpa only [marked,ite_true] using condition
        subst chosen
        exact (closedTowerTagLabels vertices entry marks depth hist).forward data
      backward := fun data => ⟨⟨entry,by simp only [marked,ite_true]⟩,
        (closedTowerTagLabels vertices entry marks depth hist).backward data⟩
      left_inverse := by
        rintro ⟨⟨chosen,condition⟩,data⟩
        have same : chosen=entry := by simpa only [marked,ite_true] using condition
        subst chosen
        apply Sigma.ext (Subtype.ext rfl)
        exact heq_of_eq ((closedTowerTagLabels vertices entry marks depth hist).left_inverse data)
      right_inverse := fun data => (closedTowerTagLabels vertices entry marks depth hist).right_inverse data }
    exact Nat.card_congr ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse⟩
  · have flag : decide (marks entry)=false := decide_eq_false marked
    simp only [MarkedTowerOriginalMixedEntrySignatureStock,flag,Bool.false_eq_true,ite_false]
    let labels : LabelIso (ClosedTowerReturnedStock vertices entry marks depth hist)
        (MarkedTowerOriginalEntryColoredReturnedSignaturePopulation vertices marks false depth hist) := {
      forward := fun data => ⟨⟨data.fst.val,decide_eq_false
        (by simpa only [marked,ite_false] using data.fst.property)⟩,
        (closedTowerTagLabels vertices data.fst.val marks depth hist).forward data.snd⟩
      backward := fun data => ⟨⟨data.fst.val,by
        simp only [marked,ite_false]
        exact of_decide_eq_false data.fst.property⟩,
        (closedTowerTagLabels vertices data.fst.val marks depth hist).backward data.snd⟩
      left_inverse := by
        intro data
        apply Sigma.ext (Subtype.ext rfl)
        exact heq_of_eq ((closedTowerTagLabels vertices data.fst.val marks depth hist).left_inverse data.snd)
      right_inverse := by
        intro data
        apply Sigma.ext (Subtype.ext rfl)
        exact heq_of_eq ((closedTowerTagLabels vertices data.fst.val marks depth hist).right_inverse data.snd) }
    exact Nat.card_congr ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse⟩

end ReducibleFlow.Statement
