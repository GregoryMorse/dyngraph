module
public import IndexedRead
public import CertificateMachine
public import TreeCompare

@[expose] public section

/-! Extract a tree by reading the actual certificate heap and member links.
No ghost shape or member list is an argument of the executable reader. -/
namespace DynamicLexBFS.StoredExtract
open History CertificateHeap
variable {α : Type}

def read (heap : Heap α) (links : IndexedLinks.Heap (Sum Nat α))
    (memberFuel : Nat) : Nat → Nat → Option (Tree α) × Nat
  | 0,_ => (none,1)
  | fuel+1,id =>
      match heap id with
      | none => (none,1)
      | some node =>
          match node.data with
          | .cell c =>
              let members := IndexedRead.read links c memberFuel
              (members.1.map Tree.cell,members.2+3)
          | .done v t => (some (.done v t),4)
          | .branch k t left right =>
              let l := read heap links memberFuel fuel left
              let r := read heap links memberFuel fuel right
              let out := match l.1,r.1 with
                | some a,some b => some (.branch k t [] a b)
                | _,_ => none
              (out,l.2+r.2+6)

theorem read_correct_cost (heap : Heap α)
    (links : IndexedLinks.Heap (Sum Nat α)) (cells : Nat → List α)
    (shape : Shape α) (parent born fuel memberFuel : Nat)
    (hp : Rep heap parent born shape)
    (hr : ∀ c, IndexedLinks.Rep links (.inl c) ((cells c).map Sum.inr))
    (hf : (handles shape).length ≤ fuel)
    (hm : ∀ c ∈ slots shape, (cells c).length ≤ memberFuel) :
    (read heap links memberFuel fuel (root shape)).1 = some (interpret cells shape) ∧
      (read heap links memberFuel fuel (root shape)).2 ≤ 6*TreeCompare.weight (interpret cells shape) := by
  induction shape generalizing parent born fuel with
  | cell i c =>
    cases fuel with
    | zero => simp only [handles,List.length_singleton] at hf; omega
    | succ fuel =>
      have hd := IndexedRead.read_correct_cost links c memberFuel (cells c) (hr c)
        (hm c (by simp [slots]))
      change heap i = some ⟨parent,born,.cell c⟩ at hp
      refine ⟨?_,?_⟩
      · change (read heap links memberFuel (fuel+1) i).1 = some (.cell (cells c))
        simp only [read,hp,hd.1,Option.map_some]
      · change (read heap links memberFuel (fuel+1) i).2 ≤ 6*((cells c).length+1)
        simp only [read,hp]
        have hb := hd.2
        omega
  | done i v t =>
    cases fuel with
    | zero => simp only [handles,List.length_singleton] at hf; omega
    | succ fuel =>
      change heap i = some ⟨parent,born,.done v t⟩ at hp
      change (read heap links memberFuel (fuel+1) i).1 = some (.done v t) ∧
        (read heap links memberFuel (fuel+1) i).2 ≤ 6
      simp [read,hp]
  | branch i k t l r ihl ihr =>
    cases fuel with
    | zero => simp only [handles,List.length_cons,List.length_append] at hf; omega
    | succ fuel =>
      have hl := ihl i t fuel hp.2.1
        (by simp only [handles,List.length_cons,List.length_append] at hf; omega)
        (fun c hc => hm c (by simp [slots,hc]))
      have hright := ihr i t fuel hp.2.2
        (by simp only [handles,List.length_cons,List.length_append] at hf; omega)
        (fun c hc => hm c (by simp [slots,hc]))
      refine ⟨?_,?_⟩
      · change (read heap links memberFuel (fuel+1) i).1 =
          some (.branch k t [] (interpret cells l) (interpret cells r))
        simp only [read,hp.1,hl.1,hright.1]
      · change (read heap links memberFuel (fuel+1) i).2 ≤
          6*(0+1+TreeCompare.weight (interpret cells l)+TreeCompare.weight (interpret cells r))
        simp only [read,hp.1]
        have hb := hl.2
        have hc := hright.2
        omega

theorem interpret_weight_bound (cells : Nat → List α) (shape : Shape α) :
    TreeCompare.weight (interpret cells shape) ≤
      (handles shape).length+(vertices (interpret cells shape)).length := by
  induction shape with
  | cell i c => simp only [TreeCompare.weight,interpret,handles,vertices,List.length_singleton]; omega
  | done i v t => simp [TreeCompare.weight,interpret,handles,vertices]
  | branch i k t l r ihl ihr =>
    simp only [interpret,TreeCompare.weight,handles,vertices,List.length_nil,
      List.length_cons,List.length_append]
    omega

theorem cell_length_bound (cells : Nat → List α) (shape : Shape α)
    (c : Nat) (hc : c ∈ slots shape) :
    (cells c).length ≤ (vertices (interpret cells shape)).length := by
  induction shape with
  | cell i d =>
    have he : c=d := List.mem_singleton.mp hc
    subst c
    exact Nat.le_refl _
  | done i v t => simp [slots] at hc
  | branch i k t l r ihl ihr =>
    rcases List.mem_append.mp hc with hl | hr
    · have hb := ihl hl
      simp only [interpret,vertices,List.length_append]
      omega
    · have hb := ihr hr
      simp only [interpret,vertices,List.length_append]
      omega

end DynamicLexBFS.StoredExtract
