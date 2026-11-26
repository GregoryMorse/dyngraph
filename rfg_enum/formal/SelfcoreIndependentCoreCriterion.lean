module
public import SelfcoreChainMinimumRecovery
public import HierarchyInsideRelationTransport

@[expose] public section

/-! Exact original core-shape reduction to independent internal cell
hierarchies, with all proper clean cells retained, including whole cells.
This is a structural equivalence, not a native grammar certificate. -/
namespace ReducibleFlow.Formal
universe u v
variable {V : Type u} {Q : Type v}
open Classical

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

public theorem internalHierarchy (vertices : FiniteListing V) {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (data : SingleEntryInflationData outer label entry) (q : Q) :
    EntryHierarchy data.internal (fun a => label a=q) (entry q) := by
  apply hu_has_hierarchy_bounded vertices.elements vertices.complete vertices.elements.length vertices.elements
    (fun a => label a=q) (entry q) (Nat.le_refl _) (fun a _ => vertices.complete a) (entryIn q)
  · intro a b outside inside edge
    exact False.elim (outside ((data.internal_supported a b edge).trans inside))
  · intro a inside
    have path := data.internal_strong (entry q) a ((entryIn q).trans inside.symm)
    simpa only [entryIn q] using path
  · exact data.internal_hu q

public theorem immediateCell (_vertices : FiniteListing V) {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (root : Q) (outer : StrongRootedGraph Q root)
    (data : SingleEntryInflationData outer.val label entry)
    (singleton : ∀ a,label a=root → a=entry root) (flat : Acyclic (deleteVertex outer.val root))
    (t : V) (different : t≠entry root) :
    ChildRegion (singleEntryInflationRelation data) (fun _ => True) (entry root) t=(fun a => label a=label t) := by
  have whole := child_region_global_scc (E := singleEntryInflationRelation data) (S := fun _ => True)
    (root := entry root) (t := t) (fun _ _ outside _ _ => False.elim (outside trivial)) trivial
  rw [whole]
  funext a
  apply propext
  rw [single_entry_inflation_flat_level_deleted_scc_exact data entryIn root singleton flat]
  constructor
  · rintro ⟨_,same⟩; exact same.symm
  · intro same
    refine ⟨?_,same.symm⟩
    intro equal
    exact different (singleton t (same.symm.trans ((congrArg label equal).trans (entryIn root))))

theorem selfcore_independent_inflation_original_core_shape_local_cells_iff
    (vertices : FiniteListing V) {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (root : Q) (outer : StrongRootedGraph Q root)
    (data : SingleEntryInflationData outer.val label entry) (marks : V → Prop)
    (singleton : ∀ a,label a=root → a=entry root) (flat : Acyclic (deleteVertex outer.val root)) :
    CoreSelfcoreShape (selfcoreIndependentInflationState vertices entryIn root outer data marks) ↔
      ∀ q,q≠root → ∀ S e,HierarchyDescent data.internal (fun a => label a=q) (entry q) S e →
        (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a := by
  let E := singleEntryInflationRelation data
  let state := selfcoreIndependentInflationState vertices entryIn root outer data marks
  have hierarchy := (hierarchy_characterization vertices.elements vertices.complete (state.strong state.header)).mp state.headerValid
  change EntryHierarchy E (fun _ => True) (entry root) at hierarchy
  have flow : FlowOn E (fun _ => True) (entry root) := by
    intro a _
    have path : Reach E (entry root) a := state.strong state.header a
    simpa only [inside_true_eq] using path
  have cellFlow : ∀ q,FlowOn E (fun a => label a=q) (entry q) := by
    intro q a member
    have path := single_entry_inflation_strong_fibers data (entry q) a ((entryIn q).trans member.symm)
    simpa only [entryIn q] using path
  have ports : ∀ q,∀ a b,¬ (label a=q) → label b=q → E a b → b=entry q := by
    intro q a b outside member edge
    exact (single_entry_inflation_common_entry data a b (fun same => outside (same.trans member)) edge).trans (congrArg entry member)
  have cellTop : ∀ q,q≠root → HierarchyDescent E (fun _ => True) (entry root) (fun a => label a=q) (entry q) := by
    intro q different
    have pointNe : entry q≠entry root := fun equal => different ((entryIn q).symm.trans ((congrArg label equal).trans (entryIn root)))
    have region := immediateCell vertices entryIn root outer data singleton flat (entry q) pointNe
    rw [entryIn q] at region
    cases hierarchy with
    | node rootIn ambient headers headersIn children =>
      have certificate := children (entry q) trivial pointNe
      have member := headersIn (entry q) trivial pointNe
      rw [region] at certificate member
      have chosenPorts := entry_from_child certificate
      have same := common_entry_unique (E := E) (S := fun a => label a=q)
        (root := entry root) (d := headers (entry q)) (e := entry q)
        (by simpa only [entryIn root] using Ne.symm different) member
        (state.strong state.header (headers (entry q))) chosenPorts (ports q)
      rw [same] at certificate member
      have top : HierarchyDescent E (fun _ => True) (entry root)
          (ChildRegion E (fun _ => True) (entry root) (entry q)) (entry q) :=
        .child .self trivial pointNe (region.symm ▸ member) (region.symm ▸ certificate)
      exact region ▸ top
  constructor
  · intro shape q different S e descent clean
    have top := cellTop q different
    have actual := descent_hierarchy hierarchy top
    have moved := hierarchy_inside_descent_transfer (internalHierarchy vertices entryIn data q) actual
      (by intro a member; have path := data.internal_strong (entry q) a ((entryIn q).trans member.symm); simpa only [entryIn q] using path)
      (single_entry_inflation_fiber_relation data q).symm descent
    apply shape S e (descent_trans top moved)
    · intro member
      have atRoot := descent_subset moved (entry root) member
      exact different ((entryIn root).symm.trans atRoot).symm
    · exact clean
  · intro localShape S e descent outside clean
    change HierarchyDescent E (fun _ => True) (entry root) S e at descent
    change ¬ S (entry root) at outside
    change ∀ a,S a → ¬ marks a at clean
    rcases descent_uncons descent with ⟨same,_⟩ | ⟨t,d,_,different,member,certificate,tail⟩
    · exact False.elim (outside (by rw [same]; trivial))
    · have region := immediateCell vertices entryIn root outer data singleton flat t different
      rw [region] at member certificate tail
      have qDifferent : label t≠root := fun same => different (singleton t same)
      have headerEq := common_entry_unique (E := E) (S := fun a => label a=label t)
        (root := entry root) (d := d) (e := entry (label t))
        (by simpa only [entryIn root] using Ne.symm qDifferent) member
        (state.strong state.header d) (entry_from_child certificate) (ports (label t))
      rw [headerEq] at certificate tail
      have moved := hierarchy_inside_descent_transfer certificate (internalHierarchy vertices entryIn data (label t))
        (cellFlow (label t)) (single_entry_inflation_fiber_relation data (label t)) tail
      exact localShape (label t) qDifferent S e moved clean

end ReducibleFlow.Formal

