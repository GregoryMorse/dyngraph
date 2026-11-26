module
public import LeafMachine

@[expose] public section


/-! Subtree reclamation follows actual child fields and clears the
associated cell and completed-vertex indices. The ghost lists in Cleared
specify precisely which entries are deleted; execution never builds them. -/
namespace DynamicLexBFS.CertificateReclaim
open CertificateHeap
variable {α : Type} [DecidableEq α]

structure Stores (α : Type) where
  heap : Heap α
  cell : CertificateCellMap.Map
  done : CertificateLeafMap.Map α

def eraseDone (map : CertificateLeafMap.Map α) (v : α) : CertificateLeafMap.Map α :=
  fun w => if w = v then none else map w

def eraseRoot (state : Stores α) (i : Nat) (data : Data α) : Stores α :=
  match data with
  | .cell c => ⟨write state.heap i none,CertificateCellMap.put state.cell c none,state.done⟩
  | .done v _ => ⟨write state.heap i none,state.cell,eraseDone state.done v⟩
  | .branch _ _ _ _ => ⟨write state.heap i none,state.cell,state.done⟩

def clear : Nat → Nat → Stores α → Stores α × Nat
  | 0, _, state => (state,0)
  | fuel+1, i, state =>
    match state.heap i with
    | none => (state,1)
    | some node =>
      match node.data with
      | .branch _ _ left right =>
        let l := clear fuel left state
        let r := clear fuel right l.1
        (eraseRoot r.1 i node.data,l.2+r.2+3)
      | .cell _ | .done _ _ => (eraseRoot state i node.data,4)

def doneVertices (shape : Shape α) : List α := (CertificateLeafMap.rows shape).map Prod.fst

def Cleared (old new : Stores α) (shape : Shape α) : Prop :=
  (∀ i, new.heap i = if i ∈ handles shape then none else old.heap i) ∧
  (∀ c, new.cell c = if c ∈ slots shape then none else old.cell c) ∧
  (∀ v, new.done v = if v ∈ doneVertices shape then none else old.done v)

def depth : Shape α → Nat
  | .cell _ _ | .done _ _ _ => 1
  | .branch _ _ _ left right => 1 + max (depth left) (depth right)

theorem clear_correct_cost (state : Stores α) (shape : Shape α) (parent born fuel : Nat)
    (hr : CertificateHeap.Rep state.heap parent born shape) (hn : (handles shape).Nodup)
    (hf : depth shape ≤ fuel) :
    Cleared state (clear fuel (root shape) state).1 shape ∧
      (clear fuel (root shape) state).2 ≤ 4 * (handles shape).length := by
  induction shape generalizing state parent born fuel with
  | cell i c =>
    cases fuel with
    | zero => simp [depth] at hf
    | succ fuel =>
      simp only [clear,root,show state.heap i = some ⟨parent,born,.cell c⟩ from hr]
      refine ⟨⟨?_,?_,?_⟩,by simp [handles]⟩
      · intro j; simp [eraseRoot,write,handles]
      · intro d; simp [eraseRoot,CertificateCellMap.put,slots]
      · intro v; simp [eraseRoot,doneVertices,CertificateLeafMap.rows]
  | done i v t =>
    cases fuel with
    | zero => simp [depth] at hf
    | succ fuel =>
      simp only [clear,root,show state.heap i = some ⟨parent,born,.done v t⟩ from hr]
      refine ⟨⟨?_,?_,?_⟩,by simp [handles]⟩
      · intro j; simp [eraseRoot,write,handles]
      · intro c; simp [eraseRoot,slots]
      · intro w; simp [eraseRoot,eraseDone,doneVertices,CertificateLeafMap.rows]
  | branch i k t left right ihl ihr =>
    cases fuel with
    | zero => simp [depth] at hf
    | succ fuel =>
      have hchildren := List.nodup_append.mp (List.nodup_cons.mp hn).2
      have hlFuel : depth left ≤ fuel := by
        have h := Nat.le_max_left (depth left) (depth right)
        change 1 + max (depth left) (depth right) ≤ fuel+1 at hf
        omega
      have hrFuel : depth right ≤ fuel := by
        have h := Nat.le_max_right (depth left) (depth right)
        change 1 + max (depth left) (depth right) ≤ fuel+1 at hf
        omega
      have hl := ihl state i t fuel hr.2.1 hchildren.1 hlFuel
      have hright : CertificateHeap.Rep (clear fuel (root left) state).1.heap i t right := by
        apply CertificateHeap.rep_frame state.heap _ i t right hr.2.2
        intro j hj
        rw [hl.1.1]
        apply ite_eq_right
        exact fun hleft => hchildren.2.2 j hleft j hj rfl
      have hrightOut := ihr (clear fuel (root left) state).1 i t fuel hright hchildren.2.1 hrFuel
      change Cleared state (clear (fuel+1) i state).1 (.branch i k t left right) ∧
        (clear (fuel+1) i state).2 ≤ 4 * (handles (.branch i k t left right)).length
      simp only [clear,hr.1]
      refine ⟨⟨?_,?_,?_⟩,?_⟩
      · intro j
        simp only [eraseRoot,write,handles,List.mem_cons,List.mem_append]
        rw [hrightOut.1.1,hl.1.1]
        by_cases hi : j = i <;> by_cases hleft : j ∈ handles left <;> by_cases hright : j ∈ handles right
          <;> simp [hi,hleft,hright]
      · intro c
        simp only [eraseRoot,slots,List.mem_append]
        rw [hrightOut.1.2.1,hl.1.2.1]
        by_cases hleft : c ∈ slots left <;> by_cases hright : c ∈ slots right <;> simp [hleft,hright]
      · intro v
        simp only [eraseRoot,doneVertices,CertificateLeafMap.rows,List.map_append,List.mem_append]
        rw [hrightOut.1.2.2,hl.1.2.2]
        change (if v ∈ doneVertices right then none else if v ∈ doneVertices left then none else state.done v) =
          if v ∈ doneVertices left ∨ v ∈ doneVertices right then none else state.done v
        by_cases hleft : v ∈ doneVertices left <;> by_cases hright : v ∈ doneVertices right <;> simp [hleft,hright]
      · simp only [handles,List.length_cons,List.length_append]
        omega

/- Fuel comes from the maintained address bound, not a subtree scan. -/
omit [DecidableEq α] in
theorem depth_bound (shape : Shape α) (next : Nat) (ho : Ordered shape)
    (hb : ∀ i ∈ handles shape, i < next) : depth shape ≤ next - root shape := by
  induction shape with
  | cell i c =>
    have hi := hb i (by simp [handles])
    simp only [depth,root]
    omega
  | done i v t =>
    have hi := hb i (by simp [handles])
    simp only [depth,root]
    omega
  | branch i k t left right ihl ihr =>
    have hl := ihl ho.2.2.1 (fun j hj => hb j (by simp [handles,hj]))
    have hr := ihr ho.2.2.2 (fun j hj => hb j (by simp [handles,hj]))
    have hi := hb i (by simp [handles])
    have hleft := hb (root left) (by simp [handles,root_member])
    have hright := hb (root right) (by simp [handles,root_member])
    have hlower := ho.1
    have hrlower := ho.2.1
    simp only [depth,root]
    omega

end DynamicLexBFS.CertificateReclaim
