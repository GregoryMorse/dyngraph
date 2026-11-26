module
public import OrdinaryBFSAdjacencyFrame
public import OrdinaryBFSReparentSpace

@[expose] public section

set_option autoImplicit false

/-! BFS:37 and S06.histories. Identify the link addresses written by
the actual edge moves of the virtual tree. Each address is determined
by the heap at its own primitive call, after preceding moves. -/
namespace DynamicLexBFS.OrdinaryBFSTreeAddressFrame
open OwnedChildLists OrdinaryBFSIndexedCandidateRows OrdinaryBFSAdjacencyFrame
variable {α : Type} [DecidableEq α]

def LinksOutside (before after : Heap α) (writes : List (Address α)) : Prop :=
  ∀ addr ∉ writes, after.next addr = before.next addr ∧ after.prev addr = before.prev addr

omit [DecidableEq α] in
theorem links_refl (heap : Heap α) : LinksOutside heap heap [] := fun _ _ => ⟨rfl,rfl⟩

omit [DecidableEq α] in
theorem links_trans (before middle after : Heap α) (first second : List (Address α))
    (a : LinksOutside before middle first) (b : LinksOutside middle after second) :
    LinksOutside before after (first ++ second) := by
  intro addr outside
  obtain ⟨x,y⟩ := a addr (fun mem => outside (List.mem_append_left _ mem))
  obtain ⟨z,w⟩ := b addr (fun mem => outside (List.mem_append_right _ mem))
  exact ⟨z.trans x,w.trans y⟩

def appended (heap : Heap α) (p v : α) : List (Address α) :=
  [heap.prev (sentinel p),member p v,sentinel p]

def removed (heap : Heap α) (p v : α) : List (Address α) :=
  [heap.prev (member p v),heap.next (member p v),member p v]

theorem append_frame (heap : Heap α) (p v : α) :
    LinksOutside heap (OwnedChildLists.append heap p v).1 (appended heap p v) := by
  let index : Index α := ⟨heap,fun _ => false,fun _ => 0⟩
  exact indexed_link_frame true index p v

theorem remove_frame (heap : Heap α) (p v : α) :
    LinksOutside heap (OwnedChildRelease.remove heap p v).1 (removed heap p v) := by
  let index : Index α := ⟨heap,fun _ => true,fun _ => 0⟩
  exact indexed_link_frame false index p v

structure TreeWrites (α : Type) where
  children : List (Address α)
  roots : List (Address α)

def EdgeFrame (before after : VirtualTree.State α) (v : α) (writes : TreeWrites α) : Prop :=
  LinksOutside before.children after.children writes.children ∧
  LinksOutside before.roots after.roots writes.roots ∧
  (∀ w, w ≠ v → after.parent w = before.parent w ∧ after.rootEdge w = before.rootEdge w) ∧
  after.present = before.present ∧ after.level = before.level

def detachWrites (r : α) (s : VirtualTree.State α) (p v : α) : TreeWrites α :=
  if p = r then ⟨[],removed s.roots r v⟩
  else
    let middle := (OwnedChildLists.append s.children r v).1
    ⟨appended s.children r v ++ removed middle p v,[]⟩

def attachWrites (r : α) (s : VirtualTree.State α) (p v : α) : TreeWrites α :=
  if p = r then ⟨[],appended s.roots r v⟩
  else
    let middle := (OwnedChildRelease.remove s.children r v).1
    ⟨removed s.children r v ++ appended middle p v,[]⟩

theorem detach_frame (r : α) (s : VirtualTree.State α) (p v : α) :
    let writes := detachWrites r s p v
    EdgeFrame s (VirtualEdges.removeEdge r s p v).1 v writes ∧
      writes.children.length+writes.roots.length ≤ 6 := by
  by_cases root : p = r
  · simp only [detachWrites,VirtualEdges.removeEdge,ite_eq_left root,EdgeFrame]
    refine ⟨⟨links_refl s.children,remove_frame s.roots r v,?_ ,by simp,by simp⟩,by simp [removed]⟩
    exact fun _ away => ⟨by simp,by simp [VirtualTree.writeFlag,away]⟩
  · simp only [detachWrites,VirtualEdges.removeEdge,ite_eq_right root,EdgeFrame,OwnedChildMove.appendRemove]
    refine ⟨⟨links_trans _ _ _ _ _ (append_frame s.children r v) (remove_frame _ p v),links_refl s.roots,
      ?_,by simp,by simp⟩,by simp [appended,removed]⟩
    exact fun _ away => ⟨by simp [OwnedChildOwners.writeParent,away],by simp⟩

theorem attach_frame (r : α) (s : VirtualTree.State α) (p v : α) :
    let writes := attachWrites r s p v
    EdgeFrame s (VirtualEdges.addEdge r s p v).1 v writes ∧
      writes.children.length+writes.roots.length ≤ 6 := by
  by_cases root : p = r
  · simp only [attachWrites,VirtualEdges.addEdge,ite_eq_left root,EdgeFrame]
    refine ⟨⟨links_refl s.children,append_frame s.roots r v,?_,by simp,by simp⟩,by simp [appended]⟩
    exact fun _ away => ⟨by simp,by simp [VirtualTree.writeFlag,away]⟩
  · simp only [attachWrites,VirtualEdges.addEdge,ite_eq_right root,EdgeFrame,OwnedChildMove.removeAppend]
    refine ⟨⟨links_trans _ _ _ _ _ (remove_frame s.children r v) (append_frame _ p v),links_refl s.roots,
      ?_,by simp,by simp⟩,by simp [appended,removed]⟩
    exact fun _ away => ⟨by simp [OwnedChildOwners.writeParent,away],by simp⟩

def InitializeOutside (before after : VirtualTree.State α) (v : α) (writes : TreeWrites α) : Prop :=
  LinksOutside before.children after.children writes.children ∧
  LinksOutside before.roots after.roots writes.roots ∧
  ∀ w, w ≠ v → after.parent w = before.parent w ∧ after.rootEdge w = before.rootEdge w ∧
    after.present w = before.present w ∧ after.level w = before.level w

omit [DecidableEq α] in
theorem edge_outside (before after : VirtualTree.State α) (v : α) (writes : TreeWrites α)
    (frame : EdgeFrame before after v writes) :
    InitializeOutside before after v writes := by
  obtain ⟨children,roots,metadata,present,level⟩ := frame
  exact ⟨children,roots,fun w away =>
    let values := metadata w away
    ⟨values.1,values.2,congrFun present w,congrFun level w⟩⟩

def emptyWrites : TreeWrites α := ⟨[],[]⟩

def prepareWrites (r : α) (s : VirtualTree.State α) (v : α) : TreeWrites α :=
  match s.parent v with
  | none =>
    let init := (OwnedChildFamily.initNode s.children v).1
    ⟨[sentinel v] ++ appended init r v,[]⟩
  | some parent =>
    if parent ≠ r ∨ s.rootEdge v = true then detachWrites r s parent v else emptyWrites

theorem initialize_links (heap : Heap α) (v : α) :
    LinksOutside heap (OwnedChildFamily.initNode heap v).1 [sentinel v] := by
  intro addr away
  have different : addr ≠ sentinel v := by simpa using away
  simp [OwnedChildFamily.initNode,IndexedLinks.initList,IndexedLinks.run,IndexedLinks.setField,
    IndexedLinks.write,different]

theorem prepare_frame (r : α) (s : VirtualTree.State α) (v : α) :
    let writes := prepareWrites r s v
    InitializeOutside s (VirtualPrepare.prepare r s v).1 v writes ∧
      writes.children.length+writes.roots.length ≤ 6 := by
  cases old : s.parent v with
  | none =>
    simp only [prepareWrites,VirtualPrepare.prepare,old,VirtualNodes.addNode,InitializeOutside]
    refine ⟨⟨links_trans _ _ _ _ _ (initialize_links s.children v) (append_frame _ r v),
      links_refl s.roots,?_⟩,by simp [appended]⟩
    intro w away
    simp [OwnedChildOwners.writeParent,VirtualTree.writeFlag,away]
  | some p =>
    by_cases real : p ≠ r ∨ s.rootEdge v = true
    · obtain ⟨locality,cap⟩ := detach_frame r s p v
      simpa only [prepareWrites,VirtualPrepare.prepare,old,ite_eq_left real] using
        And.intro (edge_outside _ _ _ _ locality) cap
    · simp only [prepareWrites,VirtualPrepare.prepare,old,ite_eq_right real,emptyWrites]
      exact ⟨⟨links_refl s.children,links_refl s.roots,fun _ _ => ⟨rfl,rfl,rfl,rfl⟩⟩,by simp⟩

def TreeWrites.thenAppend (a b : TreeWrites α) : TreeWrites α :=
  ⟨a.children ++ b.children,a.roots ++ b.roots⟩

def reparentWrites (r : α) (s : VirtualTree.State α) (p v : α) : TreeWrites α :=
  (prepareWrites r s v).thenAppend (attachWrites r (VirtualPrepare.prepare r s v).1 p v)

theorem reparent_frame (r : α) (s : VirtualTree.State α) (p v : α) :
    let writes := reparentWrites r s p v
    InitializeOutside s (VirtualReparent.reparent r s p v).1 v writes ∧
      writes.children.length+writes.roots.length ≤ 12 := by
  let mid := (VirtualPrepare.prepare r s v).1
  let new := (VirtualEdges.addEdge r mid p v).1
  let a := prepareWrites r s v
  let b := attachWrites r mid p v
  obtain ⟨⟨c₁,r₁,m₁⟩,cap₁⟩ := prepare_frame r s v
  obtain ⟨locality,cap₂⟩ := attach_frame r mid p v
  obtain ⟨c₂,r₂,m₂⟩ := edge_outside mid new v b locality
  refine ⟨⟨links_trans _ _ _ _ _ c₁ c₂,links_trans _ _ _ _ _ r₁ r₂,?_⟩,?_⟩
  · intro w away
    obtain ⟨p₁,e₁,v₁,l₁⟩ := m₁ w away
    obtain ⟨p₂,e₂,v₂,l₂⟩ := m₂ w away
    have level : (VirtualReparent.reparent r s p v).1.level w = new.level w := by
      simp [VirtualReparent.reparent,VirtualLevels.setLevel,new,mid,away]
    exact ⟨p₂.trans p₁,e₂.trans e₁,v₂.trans v₁,level.trans (l₂.trans l₁)⟩
  · change (a.children ++ b.children).length+(a.roots ++ b.roots).length ≤ 12
    change a.children.length+a.roots.length ≤ 6 at cap₁
    change b.children.length+b.roots.length ≤ 6 at cap₂
    simp only [List.length_append]
    omega

end DynamicLexBFS.OrdinaryBFSTreeAddressFrame
