module
public import CertificateFootprint

@[expose] public section


set_option autoImplicit false

/-! Every stored parent or child reference belongs to the actual current
certificate, except the null parent of the root. Consequently a removed
logical node has no reference from a retained certificate record. Other
indices and local variables have their own lifetime obligations. -/
namespace DynamicLexBFS.CertificateLivePointers
open CertificateHeap
variable {α : Type}

def ChildrenIn (keys : List Nat) : Data α → Prop
  | .cell _ | .done _ _ => True
  | .branch _ _ left right => left∈keys ∧ right∈keys

def ChildrenExclude (erased : Nat) : Data α → Prop
  | .cell _ | .done _ _ => True
  | .branch _ _ left right => left≠erased ∧ right≠erased

theorem children_mono (first second : List Nat) (data : Data α)
    (hs : ∀ key∈first,key∈second) (hc : ChildrenIn first data) : ChildrenIn second data := by
  cases data with
  | cell _ => trivial
  | done _ _ => trivial
  | branch _ _ left right => exact ⟨hs left hc.1,hs right hc.2⟩

theorem represented_references (heap : Heap α) (parent born : Nat) (shape : Shape α)
    (hr : Rep heap parent born shape) (key : Nat) (node : Node α)
    (hk : key∈handles shape) (hn : heap key=some node) :
    (node.parent=parent ∨ node.parent∈handles shape) ∧ ChildrenIn (handles shape) node.data := by
  induction shape generalizing parent born with
  | cell id slot =>
    have hi : key=id := List.mem_singleton.mp hk
    subst key
    have he : node=⟨parent,born,.cell slot⟩ := Option.some.inj (hn.symm.trans hr)
    rw [he]
    exact ⟨Or.inl rfl,True.intro⟩
  | done id vertex time =>
    have hi : key=id := List.mem_singleton.mp hk
    subst key
    have he : node=⟨parent,born,.done vertex time⟩ := Option.some.inj (hn.symm.trans hr)
    rw [he]
    exact ⟨Or.inl rfl,True.intro⟩
  | branch id kind time left right ihl ihr =>
    rcases List.mem_cons.mp hk with hi | hsub
    · subst key
      have he : node=⟨parent,born,.branch kind time (root left) (root right)⟩ :=
        Option.some.inj (hn.symm.trans hr.1)
      rw [he]
      exact ⟨Or.inl rfl,
        List.mem_cons_of_mem id (List.mem_append_left _ (root_member left)),
        List.mem_cons_of_mem id (List.mem_append_right _ (root_member right))⟩
    · rcases List.mem_append.mp hsub with hl | hright
      · have hnode := ihl id time hr.2.1 hl
        refine ⟨Or.inr ?_,children_mono _ _ _
          (fun i hi => List.mem_cons_of_mem id (List.mem_append_left _ hi)) hnode.2⟩
        rcases hnode.1 with hp | hp
        · rw [hp]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem id (List.mem_append_left _ hp)
      · have hnode := ihr id time hr.2.2 hright
        refine ⟨Or.inr ?_,children_mono _ _ _
          (fun i hi => List.mem_cons_of_mem id (List.mem_append_right _ hi)) hnode.2⟩
        rcases hnode.1 with hp | hp
        · rw [hp]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem id (List.mem_append_right _ hp)

theorem stored_references (state : CertificateRecord.State α) (shape : Shape α)
    (hv : CertificateRecord.Valid state shape) (he : CertificateFootprint.Exact state shape)
    (key : Nat) (node : Node α) (hn : state.heap key=some node) :
    (node.parent=0 ∨ node.parent∈handles shape) ∧ ChildrenIn (handles shape) node.data := by
  have hk : key∈handles shape := (he key).mp (by rw [hn]; rfl)
  exact represented_references state.heap 0 0 shape hv.stored key node hk hn

theorem removed_unreferenced (state : CertificateRecord.State α) (shape : Shape α)
    (hv : CertificateRecord.Valid state shape) (he : CertificateFootprint.Exact state shape)
    (erased : Nat) (hz : erased≠0) (ha : erased∉handles shape) :
    state.heap erased=none ∧ ∀ key node,state.heap key=some node →
      node.parent≠erased ∧ ChildrenExclude erased node.data := by
  constructor
  · cases hn : state.heap erased with
    | none => rfl
    | some node =>
      exact False.elim (ha ((he erased).mp (by rw [hn]; rfl)))
  · intro key node hn
    have hr := stored_references state shape hv he key node hn
    refine ⟨?_,?_⟩
    · intro hp
      rcases hr.1 with hnul | hmember
      · exact hz (hp.symm.trans hnul)
      · exact ha (hp ▸ hmember)
    · cases hd : node.data with
      | cell _ => trivial
      | done _ _ => trivial
      | branch _ _ left right =>
        have hc : left∈handles shape ∧ right∈handles shape := by
          simpa only [ChildrenIn,hd] using hr.2
        exact ⟨fun hl => ha (hl ▸ hc.1),fun hright => ha (hright ▸ hc.2)⟩

end DynamicLexBFS.CertificateLivePointers
