module
public import PaperLinearDictionary

@[expose] public section

/-! Actual tail-iterative dynamic dictionary histories with one retained
uniform affine seed. Safe is a finite-word numeric domain, not a load/cost
or next-state assumption. Cost accumulators are ghost quantities. -/
namespace DynamicLexBFS.PaperLinearHistory
open PaperHashBuckets PaperHashChain PaperBucketRows PaperHashHistory
open PaperAffineHash PaperLinearCursor PaperLinearPolicy PaperLinearDictionary PaperVerifierMeter

def Safe (width : Nat) : List Entry → List (Action width) → Prop
  | records,[] => records.length<2^(width-2)
  | records,action::rest => records.length<2^(width-2) ∧ Safe width (after records action) rest

def control {width : Nat} : Cursor → List Entry → List (Action width) → Cursor
  | c,_,[] => c
  | c,records,action::rest => control (choose c (after records action).length) (after records action) rest

def advance {width : Nat} (seed : Seed width) (acc : Result State) (action : Action width) : Result State :=
  let out := PaperLinearDictionary.step acc.value.cursor seed acc.value.table acc.value.count action
  ⟨out.value.1,acc.words+out.words+128,acc.requests+out.requests⟩

def loop {width : Nat} (seed : Seed width) : Result State → List (Action width) → Result State
  | acc,[] => ⟨acc.value,acc.words+64,acc.requests⟩
  | acc,action::rest => loop seed (advance seed acc action) rest

theorem safe_final {width : Nat} (records : List Entry) (actions : List (Action width)) (hs : Safe width records actions) :
    (finalRecords records actions).length<2^(width-2) := by
  induction actions generalizing records with
  | nil => exact hs
  | cons action rest ih => exact ih (after records action) hs.2

theorem loop_correct {width : Nat} (seed : Seed width) (hw : 2≤width) (acc : Result State)
    (records : List Entry) (actions : List (Action width)) (hm : Model seed acc.value records) (hs : Safe width records actions) :
    Model seed (loop seed acc actions).value (finalRecords records actions) := by
  induction actions generalizing acc records with
  | nil => exact hm
  | cons action rest ih =>
    have hb := room_bits seed acc.value records hm hw hs.1
    have ht := (step_correct seed acc.value records action hm hb).1
    exact ih (advance seed acc action) (after records action) ht hs.2

theorem loop_cursor {width : Nat} (seed : Seed width) (hw : 2≤width) (acc : Result State)
    (records : List Entry) (actions : List (Action width)) (hm : Model seed acc.value records) (hs : Safe width records actions) :
    (loop seed acc actions).value.cursor=control acc.value.cursor records actions := by
  induction actions generalizing acc records with
  | nil => rfl
  | cons action rest ih =>
    have hb := room_bits seed acc.value records hm hw hs.1
    have ht := step_correct seed acc.value records action hm hb
    have hnext : (advance seed acc action).value.cursor=choose acc.value.cursor (after records action).length := ht.2.1
    have hr := ih (advance seed acc action) (after records action) ht.1 hs.2
    simpa only [loop,control,hnext] using hr

theorem loop_mean {width : Nat} (hw : 2≤width) (acc : Seed width → Result State) (c : Cursor)
    (records : List Entry) (actions : List (Action width))
    (hm : ∀ seed,Model seed (acc seed).value records) (hcur : ∀ seed,(acc seed).value.cursor=c)
    (hs : Safe width records actions) :
    mean (fun seed => units (loop seed (acc seed) actions))≤mean (fun seed => units (acc seed))+
      131072*(actions.length+1)*samples width := by
  induction actions generalizing acc c records with
  | nil =>
    have he : (fun seed => units (loop seed (acc seed) []))=(fun seed => units (acc seed)+64) := by
      funext seed;simp only [loop,units];omega
    rw [he,mean_add,mean_constant]
    simp only [List.length_nil,Nat.zero_add,Nat.mul_one]
    omega
  | cons action rest ih =>
    let anchor := sample width 0 0
    have ha := hm anchor
    have hv : Valid c := by rw [←hcur anchor];exact ha.valid
    have hc : capacity c=max 1 records.length := by rw [←hcur anchor,ha.cap_eq,ha.count_eq]
    have hb : c.bits+2≤width := by rw [←hcur anchor];exact room_bits anchor (acc anchor).value records ha hw hs.1
    let tables := fun seed => (acc seed).value.table
    have hrows : ∀ seed,Rows (route c seed) (tables seed) records := by
      intro seed
      have hr := (hm seed).rows
      rw [hcur seed] at hr
      exact hr
    have hcost := step_mean (width:=width) c hv hb tables records action hrows ha.words hc
    let nextAcc := fun seed => advance seed (acc seed) action
    have hmodel : ∀ seed,Model seed (nextAcc seed).value (after records action) := by
      intro seed
      exact (step_correct seed (acc seed).value records action (hm seed) (by rw [hcur seed];exact hb)).1
    have hcursor : ∀ seed,(nextAcc seed).value.cursor=choose c (after records action).length := by
      intro seed
      have ht := (step_correct seed (acc seed).value records action (hm seed) (by rw [hcur seed];exact hb)).2.1
      rw [hcur seed] at ht
      simpa only [nextAcc,advance,hcur seed] using ht
    have ht := ih nextAcc (choose c (after records action).length) (after records action) hmodel hcursor hs.2
    have he : (fun seed => units (nextAcc seed))=
        (fun seed => units (acc seed)+units (PaperLinearDictionary.step c seed (tables seed) records.length action)+128) := by
      funext seed
      simp only [nextAcc,advance,units,hcur seed,(hm seed).count_eq,tables]
      omega
    have hadv : mean (fun seed => units (nextAcc seed))≤mean (fun seed => units (acc seed))+131072*samples width := by
      rw [he,mean_add,mean_add,mean_constant]
      omega
    change mean (fun seed => units (loop seed (nextAcc seed) rest))≤_
    simp only [List.length_cons,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at ht ⊢
    omega

def create (fresh : Table) : Result State :=
  let head := write fresh 1 []
  ⟨⟨⟨0,0⟩,fun b => if b=1 then head b else [],0⟩,512,0⟩

theorem create_correct {width : Nat} (seed : Seed width) (fresh : Table) : Model seed (create fresh).value [] := by
  refine ⟨(by change 0<1;decide),rfl,rfl,?_,⟨List.nodup_nil,by intro entry he;cases he⟩⟩
  intro b
  simp only [create,write,List.filter_nil]
  by_cases hb : b=1 <;> simp [hb]

def run {width : Nat} (seed : Seed width) (fresh : Table) (actions : List (Action width)) : Result State :=
  loop seed (create fresh) actions

theorem initialized_correct_mean {width : Nat} (hw : 2≤width) (fresh : Table) (actions : List (Action width))
    (hs : Safe width [] actions) :
    (∀ seed,Model seed (run seed fresh actions).value (finalRecords [] actions) ∧
      (run seed fresh actions).value.cursor=control ⟨0,0⟩ [] actions) ∧
    mean (fun seed => units (run seed fresh actions))≤262144*(actions.length+1)*samples width := by
  refine ⟨fun seed => ⟨loop_correct seed hw (create fresh) [] actions (create_correct seed fresh) hs,
    loop_cursor seed hw (create fresh) [] actions (create_correct seed fresh) hs⟩,?_⟩
  have ht := loop_mean hw (fun _ => create fresh) ⟨0,0⟩ [] actions (fun seed => create_correct seed fresh) (fun _ => rfl) hs
  change mean (fun seed => units (loop seed (create fresh) actions))≤_
  have he : (fun _ : Seed width => units (create fresh))=(fun _ => 512) := by funext seed;rfl
  rw [he,mean_constant] at ht
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at ht ⊢
  omega

theorem initialized_controls_independent {width : Nat} (hw : 2≤width) (first second : Seed width) (fresh : Table)
    (actions : List (Action width)) (hs : Safe width [] actions) :
    (run first fresh actions).value.cursor=(run second fresh actions).value.cursor ∧
      (run first fresh actions).value.count=(run second fresh actions).value.count := by
  have hl := (initialized_correct_mean hw fresh actions hs).1 first
  have hr := (initialized_correct_mean hw fresh actions hs).1 second
  exact ⟨hl.2.trans hr.2.symm,hl.1.count_eq.trans hr.1.count_eq.symm⟩

end DynamicLexBFS.PaperLinearHistory
