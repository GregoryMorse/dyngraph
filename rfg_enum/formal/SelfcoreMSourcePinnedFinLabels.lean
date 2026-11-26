module
public import SelfcoreOriginalNodeMActualShooterSum

@[expose] public section

/-! Actual finite M primitive labels are pinned at header/child/return 0/1/2.
The remaining source size is the whole physical ordinary-label population. -/
namespace ReducibleFlow.Formal
open Classical
universe u

noncomputable def selfcoreMSourcePinnedFinLabels {Q : Type u}
    (vertices : FiniteListing Q) (h child r : Q)
    (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child) :
  LabelIso Q (Fin ((subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length+3)) := by
  let ordinary := subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r)
  let labels := listingLabelIso ordinary
  let forward := fun a : Q =>
    if atRoot : a=h then (⟨0,by omega⟩ : Fin (ordinary.elements.length+3)) else
    if atChild : a=child then ⟨1,by omega⟩ else
    if atReturn : a=r then ⟨2,by omega⟩ else
      ⟨(labels.forward ⟨a,atRoot,atChild,atReturn⟩).val+3,by have bound := (labels.forward ⟨a,atRoot,atChild,atReturn⟩).isLt; omega⟩
  let backward := fun a : Fin (ordinary.elements.length+3) =>
    if zero : a.val=0 then h else if one : a.val=1 then child else if two : a.val=2 then r else
      (labels.backward ⟨a.val-3,by have bound : a.val<ordinary.elements.length+3 := a.isLt; omega⟩).val
  refine ⟨forward,backward,?_,?_⟩
  · intro a
    by_cases atRoot : a=h
    · subst a
      simp [forward,backward]
    · by_cases atChild : a=child
      · subst a
        simp [forward,backward,atRoot]
      · by_cases atReturn : a=r
        · subst a
          simp [forward,backward,atRoot,atChild]
        · let point : {a : Q // a≠h ∧ a≠child ∧ a≠r} := ⟨a,atRoot,atChild,atReturn⟩
          have nonzero : (labels.forward point).val+3≠0 := by omega
          have notOne : (labels.forward point).val+3≠1 := by omega
          have notTwo : (labels.forward point).val+3≠2 := by omega
          simp only [forward,dite_eq_right atRoot,dite_eq_right atChild,dite_eq_right atReturn]
          change backward ⟨(labels.forward point).val+3,_⟩=a
          simp only [backward,dite_eq_right nonzero,dite_eq_right notOne,dite_eq_right notTwo]
          have same : (⟨(labels.forward point).val+3-3,by have bound := (labels.forward point).isLt; omega⟩ : Fin ordinary.elements.length)=labels.forward point := by
            apply Fin.ext
            change (labels.forward point).val+3-3=(labels.forward point).val
            omega
          rw [same,labels.left_inverse]
  · intro a
    have bound : a.val<ordinary.elements.length+3 := a.isLt
    by_cases zero : a.val=0
    · simp only [backward,dite_eq_left zero,forward,dite_eq_left rfl]
      exact Fin.ext zero.symm
    · by_cases one : a.val=1
      · simp only [backward,dite_eq_right zero,dite_eq_left one,forward,dite_eq_right childDifferent]
        exact Fin.ext one.symm
      · by_cases two : a.val=2
        · simp only [backward,dite_eq_right zero,dite_eq_right one,dite_eq_left two,forward,
            dite_eq_right (Ne.symm returnDifferent),dite_eq_right returnNotChild]
          exact Fin.ext two.symm
        · let index : Fin ordinary.elements.length := ⟨a.val-3,by omega⟩
          let point := labels.backward index
          simp only [backward,dite_eq_right zero,dite_eq_right one,dite_eq_right two]
          change forward point.val=a
          simp only [forward,dite_eq_right point.property.1,dite_eq_right point.property.2.1,dite_eq_right point.property.2.2]
          apply Fin.ext
          have recovered := congrArg Fin.val (labels.right_inverse index)
          change (labels.forward point).val=a.val-3 at recovered
          change (labels.forward point).val+3=a.val
          omega

theorem selfcore_M_source_pinned_Fin_ALL_role_coordinates {Q : Type u}
    (vertices : FiniteListing Q) (h child r : Q)
    (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child) :
  (selfcoreMSourcePinnedFinLabels vertices h child r childDifferent returnDifferent returnNotChild).forward h=⟨0,by omega⟩ ∧
  (selfcoreMSourcePinnedFinLabels vertices h child r childDifferent returnDifferent returnNotChild).forward child=⟨1,by omega⟩ ∧
  (selfcoreMSourcePinnedFinLabels vertices h child r childDifferent returnDifferent returnNotChild).forward r=⟨2,by omega⟩ := by
  constructor
  · simp [selfcoreMSourcePinnedFinLabels]
  · constructor
    · simp [selfcoreMSourcePinnedFinLabels,childDifferent]
    · simp [selfcoreMSourcePinnedFinLabels,Ne.symm returnDifferent,returnNotChild]

theorem selfcore_M_source_pinned_Fin_exact_WHOLE_physical_arity {Q : Type u}
    (vertices : FiniteListing Q) (h child r : Q)
    (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child) :
  vertices.elements.length=(subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length+3 := by
  let labels := selfcoreMSourcePinnedFinLabels vertices h child r childDifferent returnDifferent returnNotChild
  have count := bijection_listing_length vertices
    (finListing ((subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length+3))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact count.trans (fin_listing_length _)

noncomputable def selfcoreMSourcePinnedFinPrimitive {Q : Type u}
    (vertices : FiniteListing Q) (h child r : Q)
    (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child)
    (primitive : FlatMarkedWholeIsGraph Q h child r) :
  FlatMarkedWholeIsGraph
    (Fin ((subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length+3))
    ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩ := by
  let labels := selfcoreMSourcePinnedFinLabels vertices h child r childDifferent returnDifferent returnNotChild
  let n := (subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length
  let E := fun a b : Fin (n+3) => primitive.val.val.val (labels.backward a) (labels.backward b)
  let iso : GraphIso primitive.val.val.val E := {
    forward := labels.forward
    backward := labels.backward
    left_inverse := labels.left_inverse
    right_inverse := labels.right_inverse
    edge_iff := by intro a b; change _ ↔ primitive.val.val.val _ _; rw [labels.left_inverse,labels.left_inverse] }
  have roles := selfcore_M_source_pinned_Fin_ALL_role_coordinates vertices h child r childDifferent returnDifferent returnNotChild
  have strong := graph_iso_strong iso primitive.val.val.property.1
  have flat := graph_iso_acyclic (iso.deleted h) primitive.val.val.property.2.1
  change Acyclic (deleteVertex E (labels.forward h)) at flat
  rw [roles.1] at flat
  have valid := iso_hu iso (collapse_hu primitive.val.property)
  change HUreducible E (labels.forward child) at valid
  rw [roles.2.1] at valid
  refine ⟨⟨⟨E,strong,flat,?_⟩,?_⟩,?_,?_⟩
  · intro a
    exact primitive.val.val.property.2.2 (labels.backward a)
  · exact (finite_collapse_iff_hu (finListing (n+3)).elements (finListing (n+3)).complete (strong ⟨1,by omega⟩)).mpr valid
  · intro b edge
    have returned : labels.backward (⟨2,by omega⟩ : Fin (n+3))=r :=
      (congrArg labels.backward roles.2.2).symm.trans (labels.left_inverse r)
    change primitive.val.val.val (labels.backward ⟨2,by omega⟩) (labels.backward b) at edge
    rw [returned] at edge
    have root := primitive.property.1 (labels.backward b) edge
    exact (labels.right_inverse b).symm.trans ((congrArg labels.forward root).trans roles.1)
  · have marked : ∀ a,labels.forward a≠(⟨2,by omega⟩ : Fin (n+3)) ↔ a≠r := by
      intro a
      rw [← roles.2.2]
      exact ⟨fun different same => different (congrArg labels.forward same),fun different same => different (label_iso_injective labels same)⟩
    let survivors := markedSubtypeLabels labels (fun a => a≠r) (fun a => a≠(⟨2,by omega⟩ : Fin (n+3))) marked
    let survivorIso : GraphIso (inducedRelation primitive.val.val.val (fun a => a≠r))
        (inducedRelation E (fun a => a≠(⟨2,by omega⟩ : Fin (n+3)))) := {
      forward := survivors.forward
      backward := survivors.backward
      left_inverse := survivors.left_inverse
      right_inverse := survivors.right_inverse
      edge_iff := by
        intro a b
        change primitive.val.val.val a.val b.val ↔
          primitive.val.val.val (labels.backward (labels.forward a.val)) (labels.backward (labels.forward b.val))
        rw [labels.left_inverse,labels.left_inverse] }
    exact graph_iso_strong survivorIso primitive.property.2

theorem selfcore_M_source_pinned_Fin_FULL_physical_key_exact {Q : Type}
    (vertices : FiniteListing Q) (h child r : Q)
    (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child)
    (primitive : FlatMarkedWholeIsGraph Q h child r) :
  flatMarkedPhysicalMSourceKey vertices primitive.val.val.val child r=
    flatMarkedPhysicalMSourceKey
      (finListing ((subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length+3))
      (selfcoreMSourcePinnedFinPrimitive vertices h child r childDifferent returnDifferent returnNotChild primitive).val.val.val
      ⟨1,by omega⟩ ⟨2,by omega⟩ := by
  let labels := selfcoreMSourcePinnedFinLabels vertices h child r childDifferent returnDifferent returnNotChild
  let n := (subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length
  let old := primitive.val.val.val
  let native := (selfcoreMSourcePinnedFinPrimitive vertices h child r childDifferent returnDifferent returnNotChild primitive).val.val.val
  have roles := selfcore_M_source_pinned_Fin_ALL_role_coordinates vertices h child r childDifferent returnDifferent returnNotChild
  have childBack : labels.backward (⟨1,by omega⟩ : Fin (n+3))=child :=
    (congrArg labels.backward roles.2.1).symm.trans (labels.left_inverse child)
  have returnBack : labels.backward (⟨2,by omega⟩ : Fin (n+3))=r :=
    (congrArg labels.backward roles.2.2).symm.trans (labels.left_inverse r)
  have indegree := selection_size_marked_relabel vertices (finListing (n+3)) labels
    (fun a => old a r) (fun a => native a ⟨2,by omega⟩) (by
      intro a
      change old (labels.backward (labels.forward a)) (labels.backward ⟨2,by omega⟩) ↔ old a r
      rw [labels.left_inverse,returnBack])
  have outdegree := selection_size_marked_relabel vertices (finListing (n+3)) labels
    (fun a => old child a) (fun a => native ⟨1,by omega⟩ a) (by
      intro a
      change old (labels.backward ⟨1,by omega⟩) (labels.backward (labels.forward a)) ↔ old child a
      rw [labels.left_inverse,childBack])
  have shot : native (⟨1,by omega⟩ : Fin (n+3)) ⟨2,by omega⟩=old child r := by
    change old (labels.backward ⟨1,by omega⟩) (labels.backward ⟨2,by omega⟩)=old child r
    rw [childBack,returnBack]
  change (selectionSize vertices.elements (fun a => old a r)-bitValue (decide (old child r)),
      bitValue (decide (old child r)),selectionSize vertices.elements (fun a => old child a)-bitValue (decide (old child r)))=
    (selectionSize (finListing (n+3)).elements (fun a => native a ⟨2,by omega⟩)-bitValue (decide (native ⟨1,by omega⟩ ⟨2,by omega⟩)),
      bitValue (decide (native ⟨1,by omega⟩ ⟨2,by omega⟩)),selectionSize (finListing (n+3)).elements (fun a => native ⟨1,by omega⟩ a)-bitValue (decide (native ⟨1,by omega⟩ ⟨2,by omega⟩)))
  rw [indegree,outdegree,shot]

noncomputable def selfcoreOriginalNodeMSourceLiteralLevel
    (state : MarkedStrongState.{0}) (node : OriginalTowerReturnNode state)
    (valid : (node.returnState state).AllMarksValid)
    (q : MarkedLevelVertex (node.returnState state))
    (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
    (fat : MarkedLevelFatChild (node.returnState state) q) : SelfcoreLiteralMLevel := by
  let h := markedLevelLabel (node.returnState state) (node.returnState state).header
  let r := markedLevelLabel (node.returnState state) none
  have noFresh : r≠q := by
    intro same
    obtain ⟨a,marked,member⟩ := fat.2
    have fresh := (original_tower_return_fresh_fiber state node a).mp (member.trans same.symm)
    rw [fresh] at marked
    exact marked
  exact {
    size := (subtypeListing (markedLevelVertices (node.returnState state)) (fun a => a≠h ∧ a≠q ∧ a≠r)).elements.length
    graph := selfcoreMSourcePinnedFinPrimitive (markedLevelVertices (node.returnState state)) h q r different
      (selfcore_original_node_physical_return_header_different state node) noFresh
      (selfcoreOriginalNodeMPhysicalPrimitive state node valid q fat) }

theorem selfcore_original_node_source_literal_M_level_exact_WHOLE_arity
    (state : MarkedStrongState.{0}) (node : OriginalTowerReturnNode state)
    (valid : (node.returnState state).AllMarksValid)
    (q : MarkedLevelVertex (node.returnState state))
    (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
    (fat : MarkedLevelFatChild (node.returnState state) q) :
  (markedLevelVertices (node.returnState state)).elements.length=
    (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat).size+3 := by
  have noFresh : markedLevelLabel (node.returnState state) none≠q := by
    intro same
    obtain ⟨a,marked,member⟩ := fat.2
    have fresh := (original_tower_return_fresh_fiber state node a).mp (member.trans same.symm)
    rw [fresh] at marked
    exact marked
  exact selfcore_M_source_pinned_Fin_exact_WHOLE_physical_arity (markedLevelVertices (node.returnState state))
    (markedLevelLabel (node.returnState state) (node.returnState state).header) q
    (markedLevelLabel (node.returnState state) none) different
    (selfcore_original_node_physical_return_header_different state node) noFresh

theorem selfcore_original_node_source_literal_M_level_FULL_physical_key_exact
    (state : MarkedStrongState.{0}) (node : OriginalTowerReturnNode state)
    (valid : (node.returnState state).AllMarksValid)
    (q : MarkedLevelVertex (node.returnState state))
    (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
    (fat : MarkedLevelFatChild (node.returnState state) q) :
  flatMarkedPhysicalMSourceKey (markedLevelVertices (node.returnState state))
    (markedLevelRelation (node.returnState state)) q (markedLevelLabel (node.returnState state) none)=
      selfcoreLiteralMLevelKey (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat) := by
  have noFresh : markedLevelLabel (node.returnState state) none≠q := by
    intro same
    obtain ⟨a,marked,member⟩ := fat.2
    have fresh := (original_tower_return_fresh_fiber state node a).mp (member.trans same.symm)
    rw [fresh] at marked
    exact marked
  exact selfcore_M_source_pinned_Fin_FULL_physical_key_exact (markedLevelVertices (node.returnState state))
    (markedLevelLabel (node.returnState state) (node.returnState state).header) q
    (markedLevelLabel (node.returnState state) none) different
    (selfcore_original_node_physical_return_header_different state node) noFresh
    (selfcoreOriginalNodeMPhysicalPrimitive state node valid q fat)

end ReducibleFlow.Formal

