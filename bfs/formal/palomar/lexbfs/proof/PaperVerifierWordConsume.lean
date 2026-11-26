module
public import PaperVerifierWordTable
public import PaperVerifierWordSource

@[expose] public section

namespace DynamicLexBFS.PaperVerifierWordConsume
open PaperHashBuckets PaperHashChain PaperWordKeys PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperVerifierWordTable

def consume (width bits tag owner mass : Nat) : List Nat → Program width Bool
  | [] => .halt (decide (mass=0)) 64
  | v::vs => bind (read width bits tag owner v) (fun old =>
      if old.getD 0=0 then .halt false 64 else
        bind (write width bits tag owner v (some (old.getD 0-1))) (fun _ =>
          charge 64 (consume width bits tag owner (mass-1) vs)))

theorem consume_correct {width : Nat} (bits tag owner : Nat) (domain : Nat → Prop) (L : List Nat)
    (bag : TreeBagCompare.Bag Nat) (records : List Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits)
    (hd : ∀ q,domain q → q<2^bits) (hl : ∀ q,q∈L → domain q)
    (hm : Counts bits tag owner domain records bag.count)
    (hcount : ∀ q,domain q → bag.count q<2^bits) (hmass : bag.mass<2^bits) :
    let view := meaning (consume width bits tag owner bag.mass L) c records
    view.answer=(PaperVerifierCompare.consume bag L).value ∧
      view.words≤192*L.length+64 ∧ view.calls≤2*L.length := by
  induction L generalizing bag c records with
  | nil => exact ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
  | cons v vs ih =>
    have hvd : domain v := hl v List.mem_cons_self
    have hv : v<2^bits := hd v hvd
    have hr := read_meaning (width:=width) bits tag owner v records c hw ht ho hv
    rw [hm v hvd] at hr
    by_cases hz : bag.count v=0
    · refine ⟨?_,?_,?_⟩
      · simp only [consume,meaning_bind,hr,Option.getD_some,ite_eq_left hz,meaning,PaperVerifierCompare.consume]
      · simp only [consume,meaning_bind,hr,Option.getD_some,ite_eq_left hz,meaning,List.length_cons]
        omega
      · simp only [consume,meaning_bind,hr,Option.getD_some,ite_eq_left hz,meaning,List.length_cons]
        omega
    · let next := after records (action width bits tag owner v (some (bag.count v-1)))
      let cursor := PaperLinearPolicy.choose c records.length
      let nextCursor := PaperLinearPolicy.choose cursor next.length
      have hnext := write_counts bits tag owner v (bag.count v-1) domain records bag.count hm hw ht ho hv hd (by have hb := hcount v hvd;omega)
      have hvcount := hcount v hvd
      have hncount : ∀ q,domain q → (TreeBagCompare.remove bag v).count q<2^bits := by
        intro q hq
        have hb := hcount q hq
        by_cases he : q=v <;> simp only [TreeBagCompare.remove,TreeBagCompare.put,he,ite_true,ite_false] <;> omega
      have htail := ih (bag:=TreeBagCompare.remove bag v) (records:=next) (c:=nextCursor)
        (fun q hq => hl q (List.mem_cons_of_mem v hq)) hnext hncount (by change bag.mass-1<2^bits;omega)
      have hw' := write_meaning (width:=width) bits tag owner v (some (bag.count v-1)) records cursor
      dsimp only [cursor] at hw'
      simp only [consume,meaning_bind,hr,Option.getD_some,ite_eq_right hz,hw',meaning_charge]
      refine ⟨?_,?_,?_⟩
      · have hanswer := htail.1
        rw [PaperVerifierWordSource.removed_mass] at hanswer
        dsimp only [nextCursor,next,cursor] at hanswer
        rw [PaperVerifierWordSource.consume_positive bag v vs hz]
        exact hanswer
      · change 64+(64+((meaning (consume width bits tag owner (bag.mass-1) vs) nextCursor next).words+64))≤
          192*(vs.length+1)+64
        have hb : (meaning (consume width bits tag owner (bag.mass-1) vs) nextCursor next).words≤192*vs.length+64 := htail.2.1
        omega
      · change 1+(1+(meaning (consume width bits tag owner (bag.mass-1) vs) nextCursor next).calls)≤2*(vs.length+1)
        have hb : (meaning (consume width bits tag owner (bag.mass-1) vs) nextCursor next).calls≤2*vs.length := htail.2.2
        omega

end DynamicLexBFS.PaperVerifierWordConsume
