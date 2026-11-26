module
public import PaperVerifierMapBasic

@[expose] public section

namespace DynamicLexBFS.PaperVerifierMapAgrees
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperVerifierWordTable PaperVerifierMapBasic PaperVerifierWriteScope

def agrees (width bits tag expectedOwner observedOwner : Nat) : List Nat → Program width Bool
  | [] => .halt true 64
  | v::vs => bind (read width bits tag observedOwner v) (fun observed =>
      bind (read width bits tag expectedOwner v) (fun expected =>
        if observed=expected then charge 64 (agrees width bits tag expectedOwner observedOwner vs) else .halt false 64))

theorem agrees_correct {width : Nat} (bits tag expectedOwner observedOwner : Nat) (domain : Nat → Prop) (L : List Nat)
    (records : List Entry) (c : Cursor) (expected observed : RawMapCheck.Index Nat Nat)
    (he : Rep bits tag expectedOwner domain records expected) (ho : Rep bits tag observedOwner domain records observed)
    (hw : 2*bits+3≤width) (ht : tag<8) (her : expectedOwner<2^bits) (hor : observedOwner<2^bits)
    (hd : ∀ q,domain q → q<2^bits) (hl : ∀ q,q∈L → domain q) :
    let view := meaning (agrees width bits tag expectedOwner observedOwner L) c records
    view.answer=(PaperVerifierMaps.agrees expected observed L).value ∧
      view.records=records ∧ view.words≤192*L.length+64 ∧ view.calls≤2*L.length := by
  induction L generalizing c with
  | nil => exact ⟨rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | cons v vs ih =>
    have hvd : domain v := hl v List.mem_cons_self
    have hv : v<2^bits := hd v hvd
    have hreadO := read_meaning (width:=width) bits tag observedOwner v records c hw ht hor hv
    rw [ho v hvd] at hreadO
    let cursor := PaperLinearPolicy.choose c records.length
    have hreadE := read_meaning (width:=width) bits tag expectedOwner v records cursor hw ht her hv
    rw [he v hvd] at hreadE
    dsimp only [cursor] at hreadE
    let nextCursor := PaperLinearPolicy.choose cursor records.length
    have hs := ih (c:=nextCursor) (fun q hq => hl q (List.mem_cons_of_mem v hq))
    by_cases hvalue : observed v=expected v
    · simp only [agrees,meaning_bind,hreadO,hreadE,ite_eq_left hvalue,meaning_charge]
      refine ⟨?_,hs.2.1,?_,?_⟩
      · rw [PaperVerifierMapSource.agrees_equal expected observed v vs hvalue]
        exact hs.1
      · change 64+(64+((meaning (agrees width bits tag expectedOwner observedOwner vs) nextCursor records).words+64))≤192*(vs.length+1)+64
        have h := hs.2.2.1;omega
      · change 1+(1+(meaning (agrees width bits tag expectedOwner observedOwner vs) nextCursor records).calls)≤2*(vs.length+1)
        have h := hs.2.2.2;omega
    · simp only [agrees,meaning_bind,hreadO,hreadE,ite_eq_right hvalue,meaning]
      refine ⟨?_,True.intro,?_,?_⟩
      · rw [PaperVerifierMapSource.agrees_unequal expected observed v vs hvalue]
      · change 64+(64+64)≤192*(vs.length+1)+64;omega
      · change 1+(1+0)≤2*(vs.length+1);omega

theorem agrees_writes {width : Nat} (bits tag expectedOwner observedOwner : Nat) (L : List Nat) (region : Nat → Prop) :
    Writes region (agrees width bits tag expectedOwner observedOwner L) := by
  induction L with
  | nil => exact True.intro
  | cons v vs ih =>
    apply bind_writes _ _ _ (read_writes _ _ _ _ _)
    intro observed
    apply bind_writes _ _ _ (read_writes _ _ _ _ _)
    intro expected
    by_cases he : observed=expected
    · simpa only [ite_eq_left he] using charge_writes region 64 _ ih
    · simp only [ite_eq_right he,Writes]

end DynamicLexBFS.PaperVerifierMapAgrees
