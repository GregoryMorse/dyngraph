module
public import SelfcoreNativeFlatCoreAcceptance

@[expose] public section

/-! Physical cell hierarchy descents transport to the genuine native subtype.
Marks and the physical entry are retained; no proxy core predicate is used. -/
namespace ReducibleFlow.Formal
universe u v
variable {V : Type u}
open Classical

public theorem nestedInside {E : V → V → Prop} {S P : V → Prop}
    (subset : ∀ a,P a → S a) : inside (inside E P) S=inside E P := by
  funext a b
  exact propext ⟨fun edge => edge.2.2,fun edge => ⟨subset a edge.1,subset b edge.2.1,edge⟩⟩

public theorem portPrivate_SelfcoreNativeCellHierarchyTransport_nativeChild {E : V → V → Prop} {S P : V → Prop}
    (subset : ∀ a,P a → S a) (p t a : {v // S v}) :
    ChildRegion (inducedRelation E S) (fun a => P a.val) p t a ↔ ChildRegion E P p.val t.val a.val := by
  have relation : inside (inducedRelation E S) (fun a => P a.val)=inducedRelation (inside E P) S := rfl
  unfold ChildRegion DeletedSCC SameSCC
  rw [relation]
  simp only [ne_eq,Subtype.ext_iff,deleted_reach_induced_iff,nestedInside subset]

public theorem nativeHierarchy (vertices : FiniteListing V) {E : V → V → Prop} {S P : V → Prop}
    (subset : ∀ a,P a → S a) (root : {v // S v})
    (certificate : EntryHierarchy E P root.val) (flow : FlowOn E P root.val) :
    EntryHierarchy (inducedRelation E S) (fun a => P a.val) root := by
  let native := subtypeListing vertices S
  have rootIn := hierarchy_root_in certificate
  apply hu_has_hierarchy_bounded native.elements native.complete native.elements.length native.elements
    (fun a => P a.val) root (Nat.le_refl _) (fun a _ => native.complete a) rootIn
  · intro a b outside member edge
    exact Subtype.ext ((entry_from_child certificate) a.val b.val outside member edge)
  · intro a member
    have path := flow a.val member
    have lifted := (reach_induced_iff (E := inside E P) root a).mpr (by rw [nestedInside subset]; exact path)
    exact lifted
  · have valid := hu_induced (E := inside E P) root (by rw [nestedInside subset]; exact hierarchy_hu certificate)
    exact valid

theorem selfcore_physical_cell_hierarchy_descents_native_subtype
    (vertices : FiniteListing V) {E : V → V → Prop} {S T : V → Prop}
    (root : {v // S v}) (e : V) (descent : HierarchyDescent E S root.val T e) :
    ∃ member : S e,HierarchyDescent (inducedRelation E S) (fun _ => True) root
      (fun a => T a.val) ⟨e,member⟩ := by
  induction descent with
  | self =>
    refine ⟨root.property,?_⟩
    have predicate : (fun a : {v // S v} => S a.val)=(fun _ => True) := by
      funext a; exact propext ⟨fun _ => trivial,fun _ => a.property⟩
    rw [predicate]
    exact .self
  | @child P p t d parent member different entry certificate ih =>
    obtain ⟨parentIn,parentDescent⟩ := ih
    have subset := descent_subset parent
    let target : {v // S v} := ⟨t,subset t member⟩
    let chosen : {v // S v} := ⟨d,subset d entry.1⟩
    have predicate : ChildRegion (inducedRelation E S) (fun a => P a.val) ⟨p,parentIn⟩ target=
        (fun a => ChildRegion E P p t a.val) := by
      funext a
      exact propext (portPrivate_SelfcoreNativeCellHierarchyTransport_nativeChild subset ⟨p,parentIn⟩ target a)
    have childSubset : ∀ a,ChildRegion E P p t a → S a := fun a inside => subset a inside.1
    have nativeCertificate := nativeHierarchy vertices childSubset chosen certificate
      (fun a inside => child_region_strong entry inside)
    have childDescent : HierarchyDescent (inducedRelation E S) (fun _ => True) root
        (ChildRegion (inducedRelation E S) (fun a => P a.val) ⟨p,parentIn⟩ target) chosen := by
      refine .child parentDescent member (fun same => different (congrArg Subtype.val same)) ?_ ?_
      · exact (portPrivate_SelfcoreNativeCellHierarchyTransport_nativeChild subset ⟨p,parentIn⟩ target chosen).mpr entry
      · rw [predicate]; exact nativeCertificate
    exact ⟨chosen.property,predicate ▸ childDescent⟩

noncomputable def selfcoreNativeInternalCellState {Q : Type v} (vertices : FiniteListing V)
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (data : SingleEntryInflationData outer label entry)
    (marks : V → Prop) (q : Q) : MarkedStrongState.{u} := by
  let native := subtypeListing vertices (fun a => label a=q)
  let root : {a // label a=q} := ⟨entry q,entryIn q⟩
  have strong : Strong (inducedRelation data.internal (fun a => label a=q)) := by
    intro a b
    apply (reach_induced_iff a b).mpr
    have path := data.internal_strong a.val b.val (a.property.trans b.property.symm)
    simpa only [a.property] using path
  have valid := (finite_collapse_iff_hu native.elements native.complete (strong root)).mpr
    (hu_induced root (data.internal_hu q))
  exact ⟨{a // label a=q},native,inducedRelation data.internal (fun a => label a=q),root,
    (fun a => marks a.val),strong,valid⟩

theorem selfcore_native_recursive_cells_discharge_original_physical_core_shape
    {Q : Type v} (vertices : FiniteListing V) {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (root : Q) (outer : StrongRootedGraph Q root)
    (data : SingleEntryInflationData outer.val label entry) (marks : V → Prop)
    (singleton : ∀ a,label a=root → a=entry root) (flat : Acyclic (deleteVertex outer.val root))
    (nativeCore : ∀ q,q≠root → CoreSelfcoreShape (selfcoreNativeInternalCellState vertices entryIn data marks q))
    (wholeClean : ∀ q,q≠root → (∀ a,label a=q → ¬ marks a) → ∀ a,label a=q → a=entry q) :
    CoreSelfcoreShape (selfcoreIndependentInflationState vertices entryIn root outer data marks) := by
  apply (selfcore_independent_inflation_original_core_shape_local_cells_iff vertices entryIn root outer data marks singleton flat).mpr
  intro q different S e descent clean
  rcases descent_top_or_outside descent with ⟨same,_⟩ | outside
  · refine ⟨entry q,?_⟩
    rw [same]
    funext a
    exact propext ⟨wholeClean q different (fun b member => clean b (same.symm ▸ member)) a,
      fun equal => equal.symm ▸ entryIn q⟩
  · let rootCell : {a // label a=q} := ⟨entry q,entryIn q⟩
    obtain ⟨member,moved⟩ := selfcore_physical_cell_hierarchy_descents_native_subtype vertices rootCell e descent
    obtain ⟨chosen,single⟩ := nativeCore q different (fun a => S a.val) ⟨e,member⟩ moved outside
      (fun a inside => clean a.val inside)
    have chosenIn : S chosen.val := (Iff.of_eq (congrFun single chosen)).mpr rfl
    refine ⟨chosen.val,?_⟩
    funext a
    apply propext
    constructor
    · intro inside
      let cell : {a // label a=q} := ⟨a,descent_subset descent a inside⟩
      have same : cell=chosen := (Iff.of_eq (congrFun single cell)).mp inside
      exact congrArg Subtype.val same
    · intro same; exact same.symm ▸ chosenIn

end ReducibleFlow.Formal

