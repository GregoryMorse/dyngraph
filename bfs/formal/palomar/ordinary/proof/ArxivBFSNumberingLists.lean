module
public import ArxivBFSNumberingPolicy

@[expose] public section

set_option autoImplicit false

namespace DynamicLexBFS.ArxivBFSNumberingLists
open ArxivBFSNumberingFamily ArxivBFSNumberingPolicy ArxivBFSBridge Relabel

theorem parent_bound {k : Nat} (i : Fin k) : parentRank i<k := by
  have h:=i.isLt
  unfold parentRank
  split <;> omega

theorem parent_edge {k : Nat} (i : Fin k) :
    edge true (.a ⟨parentRank i,parent_bound i⟩) (.b i)=true := by
  by_cases hl : i.val+1=k <;> simp [edge,parentRank,hl,Fin.ext_iff]

theorem incoming_parent_le {k : Nat} (i j : Fin k)
    (he : edge true (.a i) (.b j)=true) : parentRank j≤i.val := by
  by_cases hl : j.val+1=k
  · simp only [parentRank,hl,ite_true];exact Nat.zero_le _
  · simp [edge] at he
    rcases he with he|⟨_,hc⟩
    · rw [he]
      simp only [parentRank,hl,ite_false]
      exact Nat.le_refl _
    · exact False.elim (hl hc)

theorem parent_le_of_before {k : Nat} (order : Order k) (i j : Fin k)
    (hb : (order.position i).val<(order.position j).val) : parentRank i≤parentRank j := by
  by_cases he : parentRank i≤parentRank j
  · exact he
  · have hr : parentRank j<parentRank i:=by omega
    have hc:=order.parent_order j i hr
    omega

theorem vertex_three_point {k : Nat} (order : Order k) (u v w : Vertex k)
    (huv : (inputRank order u).val<(inputRank order v).val)
    (hvw : (inputRank order v).val<(inputRank order w).val)
    (hew : edge true u w=true) (hen : edge true u v=false) :
    ∃ q : Vertex k,(inputRank order q).val<(inputRank order u).val ∧ edge true q v=true := by
  cases u with
  | b i => simp [edge] at hew
  | root =>
    cases w with
    | root => simp [edge] at hew
    | b j => simp [edge] at hew
    | a j =>
      cases v with
      | root => change 0<0 at huv;omega
      | a i => simp [edge] at hen
      | b i =>
        change k+1+(order.position i).val<j.val+1 at hvw
        have h:=j.isLt
        omega
  | a i =>
    cases w with
    | root => simp [edge] at hew
    | a j => simp [edge] at hew
    | b j =>
      cases v with
      | root => change i.val+1<0 at huv;omega
      | a l => exact ⟨.root,by change 0<i.val+1;omega,rfl⟩
      | b l =>
        have hb : (order.position l).val<(order.position j).val:=by
          change k+1+(order.position l).val<k+1+(order.position j).val at hvw
          omega
        have hp:=parent_le_of_before order l j hb
        have hj:=incoming_parent_le i j hew
        have hle : parentRank l≤i.val:=by omega
        have hne : parentRank l≠i.val:=by
          intro he
          have hi : (⟨parentRank l,parent_bound l⟩ : Fin k)=i:=Fin.ext he
          have hedge:=parent_edge l
          rw [hi] at hedge
          rw [hedge] at hen
          contradiction
        exact ⟨.a ⟨parentRank l,parent_bound l⟩,by change parentRank l+1<i.val+1;omega,parent_edge l⟩

def oldInput {k : Nat} : Vertex k → Fin (2*k+1)
  | .root => ⟨0,by omega⟩
  | .a i => ⟨i.val+1,by have h:=i.isLt;omega⟩
  | .b i => ⟨k+1+i.val,by have h:=i.isLt;omega⟩

theorem old_input_output {k : Nat} (p : Fin (2*k+1)) :
    oldInput (outputAt (fun i : Fin k=>i) p)=p := by
  apply Fin.ext
  unfold outputAt
  split
  · dsimp only [oldInput];omega
  · split
    · dsimp only [oldInput];omega
    · dsimp only [oldInput]
      have h:=p.isLt
      omega

theorem old_output_input {k : Nat} (v : Vertex k) :
    outputAt (fun i=>i) (oldInput v)=v := by
  cases v with
  | root => rfl
  | a i =>
    have hz : i.val+1≠0:=by omega
    have ha : i.val+1≤k:=by have h:=i.isLt;omega
    change outputAt (fun i : Fin k=>i) ⟨i.val+1,by have h:=i.isLt;omega⟩=.a i
    unfold outputAt
    rw [dite_eq_right hz,dite_eq_left ha]
    apply congrArg Vertex.a
    apply Fin.ext
    simp only
    omega
  | b i => exact output_bottom (fun i=>i) i

theorem old_vertex_three_point {k : Nat} (u v w : Vertex k)
    (huv : (oldInput u).val<(oldInput v).val) (hvw : (oldInput v).val<(oldInput w).val)
    (hew : edge false u w=true) (hen : edge false u v=false) :
    ∃ q : Vertex k,(oldInput q).val<(oldInput u).val ∧ edge false q v=true := by
  cases u with
  | b i => simp [edge] at hew
  | root =>
    cases w with
    | root => simp [edge] at hew
    | b j => simp [edge] at hew
    | a j =>
      cases v with
      | root => change 0<0 at huv;omega
      | a i => simp [edge] at hen
      | b i =>
        change k+1+i.val<j.val+1 at hvw
        have h:=j.isLt
        omega
  | a i =>
    cases w with
    | root => simp [edge] at hew
    | a j => simp [edge] at hew
    | b j =>
      simp [edge] at hew
      subst j
      cases v with
      | root => change i.val+1<0 at huv;omega
      | a l => exact ⟨.root,by change 0<i.val+1;omega,rfl⟩
      | b l =>
        change k+1+l.val<k+1+i.val at hvw
        exact ⟨.a l,by change l.val+1<i.val+1;omega,by simp [edge]⟩

theorem enumerate_position {k : Nat} (decode : Fin (2*k+1) → Vertex k) (i : Nat)
    (hi : i<(List.ofFn decode).length) :
    position (List.ofFn decode) .root i=decode ⟨i,by simpa only [List.length_ofFn] using hi⟩ := by
  rw [Relabel.position_eq (List.ofFn decode) .root i hi]
  simp only [List.getElem_ofFn]

theorem enumerate_bfs {k : Nat} (E : Vertex k → Vertex k → Bool)
    (decode : Fin (2*k+1) → Vertex k) (encode : Vertex k → Fin (2*k+1))
    (hd : ∀ p,encode (decode p)=p) (he : ∀ v,decode (encode v)=v)
    (hz : decode ⟨0,by omega⟩=.root) (hr : ∀ v,Completion.Reachable E .root v)
    (ht : ∀ u v w,(encode u).val<(encode v).val → (encode v).val<(encode w).val →
      E u w=true → E u v=false → ∃ q,(encode q).val<(encode u).val ∧ E q v=true) :
    BFSOrder E .root (List.ofFn decode) := by
  have hn : (List.ofFn decode).Nodup:=by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj hij
    have hh : decode ⟨i,by simpa only [List.length_ofFn] using hi⟩=
        decode ⟨j,by simpa only [List.length_ofFn] using hj⟩:=by
      simpa only [List.getElem_ofFn] using hij
    have hp:=congrArg encode hh
    simp only [hd] at hp
    exact congrArg Fin.val hp
  have hm : ∀ v,v∈List.ofFn decode:=by
    intro v
    exact List.mem_ofFn.mpr ⟨encode v,he v⟩
  have hpos : ∀ i (hi : i<(List.ofFn decode).length),
      (encode (position (List.ofFn decode) .root i)).val=i:=by
    intro i hi
    rw [enumerate_position decode i hi]
    exact congrArg Fin.val (hd _)
  refine ⟨?_,hn,?_,?_⟩
  · rw [List.ofFn_succ]
    change some (decode ⟨0,by omega⟩)=some .root
    exact congrArg some hz
  · intro v
    exact ⟨fun _=>hm v,fun _=>hr v⟩
  · intro i j l hij hjl hl hew hen
    have hi : i<(List.ofFn decode).length:=by omega
    have hj : j<(List.ofFn decode).length:=by omega
    obtain ⟨q,hq,hqe⟩:=ht (position (List.ofFn decode) .root i) (position (List.ofFn decode) .root j)
      (position (List.ofFn decode) .root l)
      (by rw [hpos i hi,hpos j hj];exact hij) (by rw [hpos j hj,hpos l hl];exact hjl) hew hen
    refine ⟨(encode q).val,?_,?_⟩
    · rw [hpos i hi] at hq
      exact hq
    · rw [enumerate_position decode (encode q).val (by simpa only [List.length_ofFn] using (encode q).isLt)]
      rw [he]
      exact hqe

theorem old_bfs {k : Nat} :
    BFSOrder (edge (k:=k) false) .root (List.ofFn (outputAt (fun i=>i))) := by
  apply enumerate_bfs (edge false) (outputAt (fun i=>i)) oldInput old_input_output old_output_input rfl
  · intro v
    exact Metric.walk_reachable (edge false) .root (shortest false v).1
  · exact old_vertex_three_point

theorem new_bfs {k : Nat} (order : Order k) :
    BFSOrder (edge true) .root (List.ofFn (outputAt order.inverse)) := by
  apply enumerate_bfs (edge true) (outputAt order.inverse) (inputRank order)
    (input_output order) (output_input order) rfl
  · intro v
    exact Metric.walk_reachable (edge true) .root (shortest true v).1
  · exact vertex_three_point order

theorem list_numbering_witness (k : Nat) (hk : 3≤k) (order : Order k) :
    BFSOrder (edge false) .root (List.ofFn (outputAt (fun i : Fin k=>i))) ∧
    BFSOrder (edge true) .root (List.ofFn (outputAt order.inverse)) ∧
    ∃ positions : Fin (k-1) → Fin (2*k+1),
      (∀ i j,positions i=positions j → i=j) ∧
      ∀ j,position (List.ofFn (outputAt order.inverse)) .root (positions j).val≠
        position (List.ofFn (outputAt (fun i : Fin k=>i))) .root (positions j).val := by
  obtain ⟨positions,hinj,hchanged⟩:=all_policy_numbering_positions k hk order
  refine ⟨old_bfs,new_bfs order,positions,hinj,?_⟩
  intro j
  rw [enumerate_position _ _ (by simpa only [List.length_ofFn] using (positions j).isLt),
    enumerate_position _ _ (by simpa only [List.length_ofFn] using (positions j).isLt)]
  exact hchanged j

end DynamicLexBFS.ArxivBFSNumberingLists
