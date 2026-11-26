module
public import History
public import Size

@[expose] public section


/-! Persistent certificate handles and their stored node fields. The Shape
is a ghost representation witness, never traversed by the local mutation
programs. Live payloads refer to partition slots; completed vertices are
stored directly. No subtree or internal member cache is a stored field. -/
namespace DynamicLexBFS.CertificateHeap
open History
variable {α : Type}

inductive Data (α : Type) where
  | cell (slot : Nat)
  | done (vertex : α) (time : Nat)
  | branch (kind : Kind α) (time left right : Nat)
  deriving DecidableEq, Repr

structure Node (α : Type) where
  parent : Nat
  born : Nat
  data : Data α
  deriving DecidableEq, Repr

abbrev Heap (α : Type) := Nat → Option (Node α)

def write (heap : Heap α) (key : Nat) (value : Option (Node α)) : Heap α :=
  fun i => if i = key then value else heap i

inductive Shape (α : Type) where
  | cell (id slot : Nat)
  | done (id : Nat) (vertex : α) (time : Nat)
  | branch (id : Nat) (kind : Kind α) (time : Nat) (left right : Shape α)
  deriving Repr

def root : Shape α → Nat
  | .cell i _ | .done i _ _ | .branch i _ _ _ _ => i

def handles : Shape α → List Nat
  | .cell i _ | .done i _ _ => [i]
  | .branch i _ _ l r => i :: (handles l ++ handles r)

def slots : Shape α → List Nat
  | .cell _ c => [c]
  | .done _ _ _ => []
  | .branch _ _ _ l r => slots l ++ slots r

def interpret (cells : Nat → List α) : Shape α → Tree α
  | .cell _ c => .cell (cells c)
  | .done _ v t => .done v t
  | .branch _ k t l r => .branch k t [] (interpret cells l) (interpret cells r)

def Rep (heap : Heap α) (parent born : Nat) : Shape α → Prop
  | .cell i c => heap i = some ⟨parent,born,.cell c⟩
  | .done i v t => heap i = some ⟨parent,born,.done v t⟩
  | .branch i k t l r => heap i = some ⟨parent,born,.branch k t (root l) (root r)⟩ ∧
      Rep heap i t l ∧ Rep heap i t r

def Ordered : Shape α → Prop
  | .cell _ _ | .done _ _ _ => True
  | .branch i _ _ l r => i < root l ∧ i < root r ∧ Ordered l ∧ Ordered r

theorem root_member (shape : Shape α) : root shape ∈ handles shape := by
  cases shape <;> simp [root,handles]

theorem interpret_clean (cells : Nat → List α) (shape : Shape α) : Clean (interpret cells shape) := by
  induction shape with
  | cell _ _ => trivial
  | done _ _ _ => trivial
  | branch _ _ _ _ _ ihl ihr => exact ⟨rfl,ihl,ihr⟩

theorem interpret_nodes (cells : Nat → List α) (shape : Shape α) :
    Size.nodes (interpret cells shape) = (handles shape).length := by
  induction shape with
  | cell _ _ => rfl
  | done _ _ _ => rfl
  | branch _ _ _ _ _ ihl ihr => simp [interpret,Size.nodes,handles,ihl,ihr]; omega

theorem rep_frame (heap other : Heap α) (parent born : Nat) (shape : Shape α)
    (hr : Rep heap parent born shape)
    (he : ∀ i ∈ handles shape, other i = heap i) : Rep other parent born shape := by
  induction shape generalizing parent born with
  | cell i c => exact (he i (by simp [handles])).trans hr
  | done i v t => exact (he i (by simp [handles])).trans hr
  | branch i k t l r ihl ihr =>
    refine ⟨(he i (by simp [handles])).trans hr.1,?_,?_⟩
    · exact ihl i t hr.2.1 (fun j hj => he j (by simp [handles,hj]))
    · exact ihr i t hr.2.2 (fun j hj => he j (by simp [handles,hj]))

theorem rep_write_frame (heap : Heap α) (parent born key : Nat) (value : Option (Node α))
    (shape : Shape α) (hr : Rep heap parent born shape) (hk : key ∉ handles shape) :
    Rep (write heap key value) parent born shape := by
  apply rep_frame heap _ parent born shape hr
  intro i hi
  have hne : i ≠ key := fun he => hk (he ▸ hi)
  simp [write,hne]

theorem root_read (heap : Heap α) (parent born : Nat) (shape : Shape α)
    (hr : Rep heap parent born shape) :
    ∃ data, heap (root shape) = some ⟨parent,born,data⟩ := by
  cases shape with
  | cell _ c => exact ⟨.cell c,hr⟩
  | done _ v t => exact ⟨.done v t,hr⟩
  | branch _ k t l r => exact ⟨.branch k t (root l) (root r),hr.1⟩

theorem parent_before (heap : Heap α) (parent born : Nat) (shape : Shape α)
    (hr : Rep heap parent born shape) (ho : Ordered shape) (hp : parent < root shape)
    (i : Nat) (node : Node α) (hi : i ∈ handles shape) (hn : heap i = some node) :
    node.parent < i := by
  induction shape generalizing parent born with
  | cell j c =>
    have he : i = j := List.mem_singleton.mp hi
    subst i
    have hnode : node = ⟨parent,born,.cell c⟩ := Option.some.inj (hn.symm.trans hr)
    simpa only [hnode,root] using hp
  | done j v t =>
    have he : i = j := List.mem_singleton.mp hi
    subst i
    have hnode : node = ⟨parent,born,.done v t⟩ := Option.some.inj (hn.symm.trans hr)
    simpa only [hnode,root] using hp
  | branch j k t l r ihl ihr =>
    rcases List.mem_cons.mp hi with he | hm
    · subst i
      have hnode : node = ⟨parent,born,.branch k t (root l) (root r)⟩ :=
        Option.some.inj (hn.symm.trans hr.1)
      simpa only [hnode,root] using hp
    · rcases List.mem_append.mp hm with hl | hright
      · exact ihl j t hr.2.1 ho.2.2.1 ho.1 hl
      · exact ihr j t hr.2.2 ho.2.2.2 ho.2.1 hright

theorem interpret_frame (old new : Nat → List α) (shape : Shape α)
    (he : ∀ c ∈ slots shape, new c = old c) : interpret new shape = interpret old shape := by
  induction shape with
  | cell i c => simp only [interpret,he c (by simp [slots])]
  | done _ _ _ => rfl
  | branch _ _ _ l r ihl ihr =>
    simp only [interpret,ihl (fun c hc => he c (by simp [slots,hc])),
      ihr (fun c hc => he c (by simp [slots,hc]))]

def initial (slot : Nat) : Heap α := write (fun _ => none) 1 (some ⟨0,0,.cell slot⟩)

theorem initial_rep (slot : Nat) : Rep (initial (α := α) slot) 0 0 (.cell 1 slot) := by
  simp [initial,Rep,write]

end DynamicLexBFS.CertificateHeap
