module
public import OrdinaryBFSInitialize
public import OrdinaryBFSLinkedInitStep

@[expose] public section

set_option autoImplicit false

/-! BFS:14,18–20. Build the actual linked representation in discovery
order, using one indexed append per nonroot vertex and no adjacency
rescans. Each parent is already allocated when its child is appended. -/
namespace DynamicLexBFS.OrdinaryBFSLinkedInit
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSParentLoop OrdinaryBFSRowCounts
open OrdinaryBFSLinkedInitStep
variable {α : Type} [DecidableEq α]

structure Buffer (α : Type) where
  tree : VirtualTree.State α
  sizes : α → Nat

def seed (r : α) : Buffer α := ⟨rootTree r,fun _ => 0⟩

def append (r : α) (b : Buffer α) (p v : α) : Buffer α :=
  ⟨(VirtualReparent.reparent r b.tree p v).1,moveCounts b.sizes none (some p)⟩

def run (r : α) (source : State α) : List α → Buffer α → Option (Buffer α)
  | [], b => some b
  | v::vs, b => do
    let p ← source.parent v
    run r source vs (append r b p v)

def linkOrder (r : α) (source : State α) : Option (Buffer α) :=
  run r source source.order.tail (seed r)

def childRow (source : State α) (done : List α) (p : α) : List α :=
  done.filter (fun v => decide (source.parent v = some p))

structure Stored (r : α) (source : State α) (done : List α) (b : Buffer α) : Prop where
  model : VirtualTree.Model r b.tree
  parent : ∀ v, VirtualTree.parent r b.tree v = if v ∈ done then source.parent v else none
  level : ∀ v, b.tree.level v = if v ∈ done then some (source.level v) else none
  rows : ∀ p, ChildRow r b.tree p (childRow source done p)
  counts : Correct r b.tree b.sizes

theorem root_stored (E : α → α → Bool) (r : α) (source : State α) (valid : Valid E r source) :
    Stored r source [r] (seed r) := by
  refine ⟨root_model r,?_,?_,?_,?_⟩
  · intro v
    by_cases same : v = r
    · subst v
      simp [seed,rootTree,VirtualTree.parent,valid.view.root_parent]
    · simp [seed,rootTree,VirtualTree.parent,same]
  · intro v
    by_cases same : v = r
    · subst v
      simp [seed,rootTree,valid.view.root_level]
    · simp [seed,rootTree,same]
  · intro p
    simpa [seed,childRow,valid.view.root_parent] using root_rows r p
  · intro p
    exact ⟨[],root_rows r p,rfl⟩

theorem append_stored (r : α) (source : State α) (done : List α) (b : Buffer α) (p v : α)
    (before : Stored r source done b) (root : r ∈ done) (parent : p ∈ done) (fresh : v ∉ done)
    (edge : source.parent v = some p) (depth : source.level v = source.level p+1) :
    Stored r source (done ++ [v]) (append r b p v) := by
  have away : v ≠ r := fun same => fresh (same.symm ▸ root)
  have apart : p ≠ v := fun same => fresh (same ▸ parent)
  have vAbsent : b.tree.present v = false := by
    apply Bool.eq_false_iff.mpr
    intro present
    obtain ⟨d,label⟩ := (before.model.level_present v).2 present
    rw [before.level v,ite_eq_right fresh] at label
    cases label
  have pPresent : b.tree.present p = true := (before.model.level_present p).1
    ⟨source.level p,(before.level p).trans (ite_eq_left parent)⟩
  obtain ⟨model,fields,_⟩ := VirtualReparent.reparent_correct_cost r b.tree p v before.model away apart pPresent
  let out := append r b p v
  have fieldParent (q : α) : VirtualTree.parent r out.tree q = if q = v then some p else VirtualTree.parent r b.tree q := by
    have h := congrArg (fun x : AuxFields.State α => x.parent q) fields
    exact h
  have fieldLevel (q : α) : out.tree.level q = if q = v then some (source.level v) else b.tree.level q := by
    have h := congrArg (fun x : AuxFields.State α => x.level q) fields
    simpa [out,append,VirtualTree.fields,AuxFields.put,before.level p,parent,depth] using h
  refine ⟨model,?_,?_,?_,?_⟩
  · intro q
    rw [fieldParent q]
    by_cases same : q = v
    · subst q
      simp [edge]
    · simp [same,before.parent q,List.mem_append]
  · intro q
    rw [fieldLevel q]
    by_cases same : q = v
    · subst q
      simp
    · simp [same,before.level q,List.mem_append]
  · intro q
    have row := fresh_append_rows r b.tree p v before.model (childRow source done) before.rows vAbsent away apart pPresent q
    change ChildRow r (VirtualReparent.reparent r b.tree p v).1 q _
    by_cases owned : q = p
    · subst q
      simpa [childRow,List.filter_append,edge] using row
    · simpa [childRow,List.filter_append,edge,owned,Ne.symm owned] using row
  · have counts := counts_moved r b.tree out.tree b.sizes v before.model model before.counts
      (fun w ne => (fieldParent w).trans (ite_eq_right ne))
    rw [before.parent v,ite_eq_right fresh,fieldParent v,ite_eq_left (rfl : v = v)] at counts
    exact counts

theorem run_total (E : α → α → Bool) (r : α) (source : State α) (valid : Valid E r source)
    (done remaining : List α) (b : Buffer α) (split : source.order = done ++ remaining)
    (root : r ∈ done) (stored : Stored r source done b) :
    ∃ out, run r source remaining b = some out ∧ Stored r source source.order out := by
  induction remaining generalizing done b with
  | nil => exact ⟨b,rfl,(by simpa using split.symm) ▸ stored⟩
  | cons v rest ih =>
    have included : v ∈ source.order := by rw [split]; simp
    have fresh : v ∉ done := by
      have distinct := valid.view.bfs.2.1
      rw [split] at distinct
      exact fun seen => (List.nodup_append.mp distinct).2.2 v seen v (by simp) rfl
    have away : v ≠ r := fun same => fresh (same.symm ▸ root)
    obtain ⟨p,_,_,edge,tight⟩ := valid.view.parents v included away
    have ranks := (earlier_parent E r source valid v p included away edge).2
    have rank : source.order.idxOf v = done.length := by
      rw [split,List.idxOf_append,ite_eq_right fresh]
      simp
    have parent : p ∈ done := by
      by_cases prior : p ∈ done
      · exact prior
      · rw [rank,split,List.idxOf_append,ite_eq_right prior] at ranks
        omega
    have next := append_stored r source done b p v stored root parent fresh edge tight
    obtain ⟨out,exec,result⟩ := ih (done ++ [v]) (append r b p v)
      (by simpa only [List.append_assoc,List.singleton_append] using split)
      (List.mem_append_left _ root) next
    exact ⟨out,by simpa [run,edge] using exec,result⟩

theorem link_order_correct (E : α → α → Bool) (r : α) (source : State α) (valid : Valid E r source) :
    ∃ out, linkOrder r source = some out ∧ Linked r source out.tree ∧
      ∀ p, out.sizes p = (source.children p).length := by
  have head := valid.view.bfs.1
  have shape : ∃ tail, source.order = r::tail := by
    cases order : source.order with
    | nil => simp [order] at head
    | cons first rest => exact ⟨rest,by simpa [order] using head⟩
  obtain ⟨tail,ordered⟩ := shape
  obtain ⟨out,exec,stored⟩ := run_total E r source valid [r] tail (seed r) ordered (by simp)
    (root_stored E r source valid)
  have rows (p : α) : ChildRow r out.tree p (source.children p) := by
    rw [valid.childLists p]
    exact stored.rows p
  refine ⟨out,by simpa [linkOrder,ordered] using exec,⟨stored.model,?_ ,rows⟩,?_⟩
  · funext v
    exact stored.level v
  · intro p
    exact correct_read r out.tree out.sizes p (source.children p) stored.model stored.counts (rows p)

end DynamicLexBFS.OrdinaryBFSLinkedInit
