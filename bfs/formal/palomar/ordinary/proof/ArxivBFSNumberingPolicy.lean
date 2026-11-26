module
public import ArxivBFSNumberingFamily

@[expose] public section

set_option autoImplicit false

namespace DynamicLexBFS.ArxivBFSNumberingPolicy
open ArxivBFSNumberingFamily

def parentRank {k : Nat} (i : Fin k) : Nat := if i.val+1=k then 0 else i.val

-- The first level keeps its old order. This records precisely the permissible
-- permutations of the last level, including either order within the first block.
structure Order (k : Nat) where
  position : Fin k → Fin k
  inverse : Fin k → Fin k
  vertex_position : ∀ i,inverse (position i)=i
  position_vertex : ∀ i,position (inverse i)=i
  parent_order : ∀ i j,parentRank i<parentRank j → (position i).val<(position j).val

theorem position_injective {k : Nat} (order : Order k) (i j : Fin k)
    (he : order.position i=order.position j) : i=j := by
  have h:=congrArg order.inverse he
  simpa only [order.vertex_position] using h

theorem middle_shift (k : Nat) (hk : 3≤k) (order : Order k) (i : Fin k)
    (hi : 0<i.val) (hl : i.val+1<k) : i.val+1≤(order.position i).val := by
  generalize heq : i.val=n
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    subst n
    have hine : i.val+1≠k:=by omega
    by_cases hone : i.val=1
    · let zero : Fin k:=⟨0,by omega⟩
      let last : Fin k:=⟨k-1,by omega⟩
      have hz : parentRank zero=0:=by simp [parentRank,zero,show 1≠k by omega]
      have ht : parentRank last=0:=by
        have h : last.val+1=k:=by dsimp only [last];omega
        simp only [parentRank,h,ite_true]
      have hp : parentRank i=1:=by
        simp only [parentRank,hine,ite_false]
        exact hone
      have hzero:=order.parent_order zero i (by rw [hz,hp];decide)
      have hlast:=order.parent_order last i (by rw [ht,hp];decide)
      have hd : (order.position zero).val≠(order.position last).val:=by
        intro he
        have hv:=position_injective order zero last (Fin.ext he)
        have hval:=congrArg Fin.val hv
        change 0=k-1 at hval
        omega
      omega
    · let previous : Fin k:=⟨i.val-1,by have h:=i.isLt;omega⟩
      have hp : previous.val=i.val-1:=rfl
      have hp0 : 0<previous.val:=by omega
      have hpl : previous.val+1<k:=by omega
      have hpn : previous.val+1≠k:=by omega
      have hparent : parentRank previous<parentRank i:=by
        simp only [parentRank,hpn,hine,ite_false]
        omega
      have hstep:=order.parent_order previous i hparent
      have hbound:=ih previous.val (by omega) previous hp0 hpl rfl
      omega

theorem no_positive_fixed (k : Nat) (hk : 3≤k) (order : Order k) (i : Fin k)
    (hi : 0<i.val) : order.position i≠i := by
  by_cases hl : i.val+1=k
  · let one : Fin k:=⟨1,by omega⟩
    have hlast : parentRank i=0:=by simp only [parentRank,hl,ite_true]
    have hone : parentRank one=1:=by simp [parentRank,one,show 2≠k by omega]
    have hbefore:=order.parent_order i one (by rw [hlast,hone];decide)
    intro he
    have hv:=congrArg Fin.val he
    have hb:=(order.position one).isLt
    omega
  · have hm:=middle_shift k hk order i hi (by have h:=i.isLt;omega)
    intro he
    have hv:=congrArg Fin.val he
    omega

def outputAt {k : Nat} (inverse : Fin k → Fin k) (p : Fin (2*k+1)) : Vertex k :=
  if hz : p.val=0 then .root else
    if ha : p.val≤k then .a ⟨p.val-1,by omega⟩ else
      .b (inverse ⟨p.val-(k+1),by have h:=p.isLt;omega⟩)

theorem output_bottom {k : Nat} (inverse : Fin k → Fin k) (i : Fin k) :
    outputAt inverse ⟨k+1+i.val,by have h:=i.isLt;omega⟩=.b (inverse i) := by
  have hzero : k+1+i.val≠0:=by omega
  have hlevel : ¬ k+1+i.val≤k:=by omega
  simp only [outputAt,hzero,hlevel,dite_false]
  congr 1
  apply congrArg inverse
  apply Fin.ext
  simp only
  omega

theorem all_policy_numbering_positions (k : Nat) (hk : 3≤k) (order : Order k) :
    ∃ positions : Fin (k-1) → Fin (2*k+1),
      (∀ i j,positions i=positions j → i=j) ∧
      ∀ j,outputAt order.inverse (positions j)≠outputAt (fun i=>i) (positions j) := by
  let positions : Fin (k-1) → Fin (2*k+1):=fun j=>⟨k+2+j.val,by have h:=j.isLt;omega⟩
  refine ⟨positions,?_,?_⟩
  · intro i j he
    have hv:=congrArg Fin.val he
    change k+2+i.val=k+2+j.val at hv
    apply Fin.ext
    omega
  · intro j
    let i : Fin k:=⟨j.val+1,by have h:=j.isLt;omega⟩
    have hp : positions j=⟨k+1+i.val,by have h:=i.isLt;omega⟩:=by
      apply Fin.ext
      dsimp only [positions,i]
      omega
    rw [hp,output_bottom,output_bottom]
    intro he
    have hv : order.inverse i=i:=Vertex.b.inj he
    have hpos:=order.position_vertex i
    rw [hv] at hpos
    exact no_positive_fixed k hk order i (by dsimp only [i];omega) hpos

def rotationPosition (k i : Nat) : Nat := if i+1=k then 0 else i+1
def rotationInverse (k i : Nat) : Nat := if i=0 then k-1 else i-1

def rotation (k : Nat) (hk : 3≤k) : Order k where
  position i := ⟨rotationPosition k i.val,by
    have h:=i.isLt
    unfold rotationPosition
    split <;> omega⟩
  inverse i := ⟨rotationInverse k i.val,by
    have h:=i.isLt
    unfold rotationInverse
    split <;> omega⟩
  vertex_position i := by
    apply Fin.ext
    change rotationInverse k (rotationPosition k i.val)=i.val
    by_cases hl : i.val+1=k
    · simp only [rotationPosition,hl,ite_true,rotationInverse]
      omega
    · have hp : i.val+1≠0:=by omega
      simp only [rotationPosition,hl,ite_false,rotationInverse,hp]
      omega
  position_vertex i := by
    apply Fin.ext
    change rotationPosition k (rotationInverse k i.val)=i.val
    by_cases hz : i.val=0
    · have hl : k-1+1=k:=by omega
      simp only [rotationInverse,hz,ite_true,rotationPosition,hl]
    · have hb:=i.isLt
      have hn : i.val-1+1≠k:=by omega
      simp only [rotationInverse,hz,ite_false,rotationPosition,hn]
      omega
  parent_order i j hp := by
    have hj : j.val+1≠k:=by intro he;simp only [parentRank,he,ite_true] at hp;omega
    have hjp : parentRank j=j.val:=by simp only [parentRank,hj,ite_false]
    change rotationPosition k i.val<rotationPosition k j.val
    by_cases hi : i.val+1=k
    · simp only [rotationPosition,hi,hj,ite_true,ite_false]
      omega
    · have hip : parentRank i=i.val:=by simp only [parentRank,hi,ite_false]
      simp only [rotationPosition,hi,hj,ite_false]
      rw [hip,hjp] at hp
      omega

def vertexRank {k : Nat} : Vertex k → Nat
  | .root => 0
  | .a i => i.val+1
  | .b i => k+i.val+1

theorem earliest_parent {k : Nat} (added : Bool) (v : Vertex k) (hv : v≠.root) :
    ∃ p,parent added v=some p ∧ edge added p v=true ∧
      ∀ u,edge added u v=true → vertexRank p≤vertexRank u := by
  cases v with
  | root => exact False.elim (hv rfl)
  | a i =>
    refine ⟨.root,rfl,rfl,?_⟩
    intro u _
    exact Nat.zero_le _
  | b i =>
    by_cases hc : added=true ∧ i.val+1=k
    · let first : Fin k:=⟨0,by have h:=i.isLt;omega⟩
      refine ⟨.a first,?_,?_,?_⟩
      · simp only [parent,hc];rfl
      · simp [edge,first,hc.1,hc.2]
      · intro u he
        cases u with
        | root => simp [edge] at he
        | b j => simp [edge] at he
        | a j => change 1≤j.val+1;omega
    · refine ⟨.a i,?_,?_,?_⟩
      · simp only [parent,hc,ite_false]
      · simp [edge]
      · intro u he
        cases u with
        | root => simp [edge] at he
        | b j => simp [edge] at he
        | a j =>
          simp only [edge,decide_eq_true_eq] at he
          rcases he with he|⟨hb,_,hl⟩
          · rw [he];exact Nat.le_refl _
          · exact False.elim (hc ⟨hb,hl⟩)

theorem actual_parent_rank {k : Nat} (i : Fin k) :
    (parent true (.b i)).map vertexRank=some (parentRank i+1) := by
  by_cases hl : i.val+1=k <;> simp [parent,parentRank,vertexRank,hl]

def inputRank {k : Nat} (order : Order k) : Vertex k → Fin (2*k+1)
  | .root => ⟨0,by omega⟩
  | .a i => ⟨i.val+1,by have h:=i.isLt;omega⟩
  | .b i => ⟨k+1+(order.position i).val,by have h:=(order.position i).isLt;omega⟩

theorem input_output {k : Nat} (order : Order k) (p : Fin (2*k+1)) :
    inputRank order (outputAt order.inverse p)=p := by
  apply Fin.ext
  unfold outputAt
  split
  · rename_i hz
    dsimp only [inputRank]
    omega
  · split
    · rename_i ha
      dsimp only [inputRank]
      omega
    · dsimp only [inputRank]
      rw [order.position_vertex]
      dsimp only
      have h:=p.isLt
      omega

theorem output_input {k : Nat} (order : Order k) (v : Vertex k) :
    outputAt order.inverse (inputRank order v)=v := by
  cases v with
  | root => rfl
  | a i =>
    have hz : i.val+1≠0:=by omega
    have ha : i.val+1≤k:=by have h:=i.isLt;omega
    change outputAt order.inverse ⟨i.val+1,by have h:=i.isLt;omega⟩=.a i
    unfold outputAt
    rw [dite_eq_right hz,dite_eq_left ha]
    apply congrArg Vertex.a
    apply Fin.ext
    simp only
    omega
  | b i =>
    change outputAt order.inverse ⟨k+1+(order.position i).val,by have h:=(order.position i).isLt;omega⟩=.b i
    rw [output_bottom,order.vertex_position]

theorem numbering_witness (k : Nat) (hk : 3≤k) :
    (∃ x y : Vertex k,edge true=Dynamic.update true (edge false) x y) ∧
    (∀ added v,Metric.Walk (edge (k:=k) added) .root v (level v) ∧
      ∀ n,Metric.Walk (edge added) .root v n → level v≤n) ∧
    (∃ target : Vertex k,parent true target≠parent false target ∧
      ∀ v,v≠target → parent true v=parent false v) ∧
    (∀ i : Fin k,(parent true (.b i)).map vertexRank=some (parentRank i+1)) ∧
    Nonempty (Order k) ∧
    ∀ order : Order k,
      (∀ v,outputAt order.inverse (inputRank order v)=v) ∧
      (∀ p,inputRank order (outputAt order.inverse p)=p) ∧
      ∃ positions : Fin (k-1) → Fin (2*k+1),
        (∀ i j,positions i=positions j → i=j) ∧
        ∀ j,outputAt order.inverse (positions j)≠outputAt (fun i=>i) (positions j) := by
  refine ⟨?_,?_,one_parent_changes k (by omega),actual_parent_rank,⟨rotation k hk⟩,?_⟩
  · exact ⟨.a ⟨0,by omega⟩,.b ⟨k-1,by omega⟩,insertion_graph k (by omega)⟩
  · intro added v
    exact shortest added v
  · intro order
    exact ⟨output_input order,input_output order,all_policy_numbering_positions k hk order⟩

end DynamicLexBFS.ArxivBFSNumberingPolicy
