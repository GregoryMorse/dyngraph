module
public import SelfcoreCountedNativeLevel

@[expose] public section

/-! ALL original hierarchy nodes of independently assembled flat levels are
exactly the root or native internal-cell nodes, with canonical physical entries.
Neither an original graph witness nor assembled hierarchy is assumed. -/
namespace ReducibleFlow.Formal
universe u v
variable {V : Type u} {Q : Type v}
open Classical

public theorem cellHierarchy (vertices : FiniteListing V) {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (data : SingleEntryInflationData outer label entry) (q : Q) :
    EntryHierarchy data.internal (fun a => label a=q) (entry q) := by
  apply hu_has_hierarchy_bounded vertices.elements vertices.complete vertices.elements.length vertices.elements
    (fun a => label a=q) (entry q) (Nat.le_refl _) (fun a _ => vertices.complete a) (entryIn q)
  · intro a b outside inside edge
    exact False.elim (outside ((data.internal_supported a b edge).trans inside))
  · intro a member
    have path := data.internal_strong (entry q) a ((entryIn q).trans member.symm)
    simpa only [entryIn q] using path
  · exact data.internal_hu q

public theorem cellRegion {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (root : Q) {outer : Q → Q → Prop}
    (data : SingleEntryInflationData outer label entry)
    (singleton : ∀ a,label a=root → a=entry root) (flat : Acyclic (deleteVertex outer root))
    (t : V) (different : t≠entry root) :
    ChildRegion (singleEntryInflationRelation data) (fun _ => True) (entry root) t=(fun a => label a=label t) := by
  rw [child_region_global_scc (E := singleEntryInflationRelation data) (S := fun _ => True)
    (root := entry root) (t := t) (fun _ _ outside _ _ => False.elim (outside trivial)) trivial]
  funext a
  apply propext
  rw [single_entry_inflation_flat_level_deleted_scc_exact data entryIn root singleton flat]
  exact ⟨fun ⟨_,same⟩ => same.symm,fun same => ⟨fun equal => different
    (singleton t (same.symm.trans ((congrArg label equal).trans (entryIn root)))),same.symm⟩⟩

theorem selfcore_independent_ALL_original_hierarchy_nodes_exact_native_cells
    (vertices : FiniteListing V) {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (root : Q) (outer : StrongRootedGraph Q root)
    (data : SingleEntryInflationData outer.val label entry)
    (singleton : ∀ a,label a=root → a=entry root) (flat : Acyclic (deleteVertex outer.val root))
    (T : V → Prop) (e : V) :
    HierarchyDescent (singleEntryInflationRelation data) (fun _ => True) (entry root) T e ↔
      (T=(fun _ => True) ∧ e=entry root) ∨
        ∃ q,q≠root ∧ HierarchyDescent data.internal (fun a => label a=q) (entry q) T e := by
  let E := singleEntryInflationRelation data
  let state := selfcoreIndependentInflationState vertices entryIn root outer data (fun _ => False)
  have hierarchy := (hierarchy_characterization vertices.elements vertices.complete (state.strong state.header)).mp state.headerValid
  change EntryHierarchy E (fun _ => True) (entry root) at hierarchy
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
    have region := cellRegion entryIn root data singleton flat (entry q) pointNe
    rw [entryIn q] at region
    cases hierarchy with
    | node rootIn ambient headers headersIn children =>
      have certificate := children (entry q) trivial pointNe
      have member := headersIn (entry q) trivial pointNe
      rw [region] at certificate member
      have same := common_entry_unique (E := E) (S := fun a => label a=q)
        (root := entry root) (d := headers (entry q)) (e := entry q)
        (by simpa only [entryIn root] using Ne.symm different) member
        (state.strong state.header (headers (entry q))) (entry_from_child certificate) (ports q)
      rw [same] at certificate member
      have top : HierarchyDescent E (fun _ => True) (entry root)
          (ChildRegion E (fun _ => True) (entry root) (entry q)) (entry q) :=
        .child .self trivial pointNe (region.symm ▸ member) (region.symm ▸ certificate)
      exact region ▸ top
  constructor
  · intro descent
    rcases descent_uncons descent with ⟨same,point⟩ | ⟨t,d,_,different,member,certificate,tail⟩
    · exact Or.inl ⟨same,point⟩
    · have region := cellRegion entryIn root data singleton flat t different
      rw [region] at member certificate tail
      have qDifferent : label t≠root := fun same => different (singleton t same)
      have headerEq := common_entry_unique (E := E) (S := fun a => label a=label t)
        (root := entry root) (d := d) (e := entry (label t))
        (by simpa only [entryIn root] using Ne.symm qDifferent) member
        (state.strong state.header d) (entry_from_child certificate) (ports (label t))
      rw [headerEq] at certificate tail
      exact Or.inr ⟨label t,qDifferent,hierarchy_inside_descent_transfer certificate
        (cellHierarchy vertices entryIn data (label t)) (cellFlow (label t))
        (single_entry_inflation_fiber_relation data (label t)) tail⟩
  · rintro (⟨same,point⟩ | ⟨q,different,descent⟩)
    · rw [same,point]; exact .self
    · have top := cellTop q different
      have actual := descent_hierarchy hierarchy top
      have moved := hierarchy_inside_descent_transfer (cellHierarchy vertices entryIn data q) actual
        (by intro a member; have path := data.internal_strong (entry q) a ((entryIn q).trans member.symm); simpa only [entryIn q] using path)
        (single_entry_inflation_fiber_relation data q).symm descent
      exact descent_trans top moved

theorem selfcore_independent_ALL_proper_nodes_recover_unique_physical_cell
    (vertices : FiniteListing V) {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (root : Q) (outer : StrongRootedGraph Q root)
    (data : SingleEntryInflationData outer.val label entry)
    (singleton : ∀ a,label a=root → a=entry root) (flat : Acyclic (deleteVertex outer.val root))
    (T : V → Prop) (e : V) :
    (HierarchyDescent (singleEntryInflationRelation data) (fun _ => True) (entry root) T e ∧ ¬ T (entry root)) ↔
      label e≠root ∧ HierarchyDescent data.internal (fun a => label a=label e) (entry (label e)) T e := by
  have nodes := selfcore_independent_ALL_original_hierarchy_nodes_exact_native_cells vertices entryIn root outer data singleton flat T e
  constructor
  · rintro ⟨descent,outside⟩
    rcases nodes.mp descent with ⟨whole,_⟩ | ⟨q,different,native⟩
    · exact False.elim (outside (by rw [whole]; trivial))
    · have inside := descent_header_in (cellHierarchy vertices entryIn data q) native
      have same := descent_subset native e inside
      exact same.symm ▸ ⟨different,native⟩
  · rintro ⟨different,native⟩
    refine ⟨nodes.mpr (Or.inr ⟨label e,different,native⟩),?_⟩
    intro member
    have same := descent_subset native (entry root) member
    exact different ((entryIn root).symm.trans same).symm

end ReducibleFlow.Formal

