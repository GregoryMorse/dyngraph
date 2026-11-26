module
public import PaperPositionWordModel
public import PaperRequestMean

@[expose] public section

/-! The actual deferred position source loops, instantiated in the concrete
dictionary. Program syntax is proof data. Scalar annotations equal the
previously checked source meter; encoding and hashing are charged in run. -/
namespace DynamicLexBFS.PaperPositionWordProgram
open PaperHashBuckets PaperHashChain PaperAffineHash PaperLinearCursor PaperLinearDictionary
open PaperRequestProgram PaperPositionWordModel PaperVerifierMeter

def clears (width bits : Nat) : List Nat → Program width Unit
  | [] => .halt () 24
  | v::rest => .ask (action width bits v none) 12 (fun _ => clears width bits rest)

def writes (width bits time : Nat) : List Nat → List Nat → Program width Unit
  | [],dead => clears width bits dead
  | v::rest,dead => .ask (action width bits v (some time)) 16 (fun _ => writes width bits (time+1) rest dead)

def finish (width bits T : Nat) (suffix dead : List Nat) := writes width bits (T+1) suffix dead

theorem clears_meaning {width : Nat} (bits : Nat) (dead : List Nat) (c : Cursor) (records : List Entry)
    (cells : PositionStore.Store Nat) (hr : Rep bits records cells) (hw : 2*bits+2≤width)
    (hb : ∀ v,v∈dead → v<2^bits) :
    Rep bits (meaning (clears width bits dead) c records).records (PaperPositionOps.clearLoop cells dead).cells ∧
    (meaning (clears width bits dead) c records).calls=dead.length ∧
    (meaning (clears width bits dead) c records).words=12*dead.length+24 := by
  induction dead generalizing c records cells with
  | nil => exact ⟨hr,rfl,rfl⟩
  | cons v rest ih =>
    have hi := edit_rep bits records cells v none hr hw (hb v List.mem_cons_self) (by intro n he;cases he)
    have ht := ih (PaperLinearPolicy.choose c (after records (action width bits v none)).length)
      (after records (action width bits v none)) (PositionStore.put cells v none) hi
      (fun u hu => hb u (List.mem_cons_of_mem _ hu))
    refine ⟨ht.1,?_,?_⟩
    · simp only [clears,meaning,List.length_cons];omega
    · simp only [clears,meaning,List.length_cons,Nat.mul_add,Nat.mul_one];omega

theorem writes_meaning {width : Nat} (bits time : Nat) (suffix dead : List Nat) (c : Cursor)
    (records : List Entry) (cells : PositionStore.Store Nat) (hr : Rep bits records cells)
    (hw : 2*bits+2≤width) (hs : ∀ v,v∈suffix → v<2^bits) (hd : ∀ v,v∈dead → v<2^bits)
    (htime : time+suffix.length≤2^width) :
    Rep bits (meaning (writes width bits time suffix dead) c records).records
      (PaperPositionOps.clearLoop (PaperPositionOps.writeLoop cells time suffix).cells dead).cells ∧
    (meaning (writes width bits time suffix dead) c records).calls=suffix.length+dead.length ∧
    (meaning (writes width bits time suffix dead) c records).words=16*suffix.length+12*dead.length+24 := by
  induction suffix generalizing time c records cells with
  | nil => simpa only [writes,PaperPositionOps.writeLoop,List.length_nil,Nat.mul_zero,Nat.zero_add] using clears_meaning bits dead c records cells hr hw hd
  | cons v rest ih =>
    have hv : time<2^width := by simp only [List.length_cons] at htime;omega
    have hi := edit_rep bits records cells v (some time) hr hw (hs v List.mem_cons_self)
      (by intro n he;have heq := Option.some.inj he;omega)
    have ht := ih (time+1) (PaperLinearPolicy.choose c (after records (action width bits v (some time))).length)
      (after records (action width bits v (some time))) (PositionStore.put cells v (some time)) hi
      (fun u hu => hs u (List.mem_cons_of_mem _ hu)) (by simp only [List.length_cons] at htime;omega)
    refine ⟨ht.1,?_,?_⟩
    · simp only [writes,meaning,List.length_cons];omega
    · simp only [writes,meaning,List.length_cons,Nat.mul_add,Nat.mul_one];omega

theorem finish_meaning {width : Nat} (bits T : Nat) (suffix dead : List Nat) (c : Cursor)
    (records : List Entry) (cells : PositionStore.Store Nat) (hr : Rep bits records cells)
    (hw : 2*bits+2≤width) (hs : ∀ v,v∈suffix → v<2^bits) (hd : ∀ v,v∈dead → v<2^bits)
    (htime : T+1+suffix.length≤2^width) :
    Rep bits (meaning (finish width bits T suffix dead) c records).records (PaperPositionOps.finish cells T suffix dead).cells ∧
    (meaning (finish width bits T suffix dead) c records).calls=
      (PaperPositionOps.finish cells T suffix dead).sets+(PaperPositionOps.finish cells T suffix dead).erases ∧
    (meaning (finish width bits T suffix dead) c records).words=(PaperPositionOps.finish cells T suffix dead).words := by
  have ht := writes_meaning bits (T+1) suffix dead c records cells hr hw hs hd htime
  have hm := PaperPositionOps.finish_metrics cells T suffix dead
  exact ⟨ht.1,by rw [hm.2.1,hm.2.2];exact ht.2.1,by rw [hm.1];exact ht.2.2⟩

theorem clears_frame {width : Nat} (bits : Nat) (dead : List Nat) (c : Cursor) (records : List Entry)
    (query : Nat) (hw : 2*bits+2≤width) (hb : ∀ v,v∈dead → v<2^bits)
    (hq : ∀ v,v∈dead → query≠PaperWordKeys.pack bits 3 0 v) :
    lookup (meaning (clears width bits dead) c records).records query=lookup records query := by
  induction dead generalizing c records with
  | nil => rfl
  | cons v rest ih =>
    change lookup (meaning (clears width bits rest) _ (after records (action width bits v none))).records query=_
    rw [ih _ _ (fun u hu => hb u (List.mem_cons_of_mem _ hu)) (fun u hu => hq u (List.mem_cons_of_mem _ hu))]
    exact edit_frame bits records v none query hw (hb v List.mem_cons_self) (by intro n he;cases he) (hq v List.mem_cons_self)

theorem writes_frame {width : Nat} (bits time : Nat) (suffix dead : List Nat) (c : Cursor) (records : List Entry)
    (query : Nat) (hw : 2*bits+2≤width) (hs : ∀ v,v∈suffix → v<2^bits) (hd : ∀ v,v∈dead → v<2^bits)
    (hq : ∀ v,v∈suffix++dead → query≠PaperWordKeys.pack bits 3 0 v) (htime : time+suffix.length≤2^width) :
    lookup (meaning (writes width bits time suffix dead) c records).records query=lookup records query := by
  induction suffix generalizing time c records with
  | nil => exact clears_frame bits dead c records query hw hd (by simpa only [List.nil_append] using hq)
  | cons v rest ih =>
    have hv : time<2^width := by simp only [List.length_cons] at htime;omega
    have hrest : ∀ u,u∈rest++dead → query≠PaperWordKeys.pack bits 3 0 u := by
      intro u hu;exact hq u (List.mem_cons_of_mem _ hu)
    change lookup (meaning (writes width bits (time+1) rest dead) _ (after records (action width bits v (some time)))).records query=_
    rw [ih (time+1) _ _ (fun u hu => hs u (List.mem_cons_of_mem _ hu)) hrest
      (by simp only [List.length_cons] at htime;omega)]
    exact edit_frame bits records v (some time) query hw (hs v List.mem_cons_self)
      (by intro n he;have heq := Option.some.inj he;omega) (hq v List.mem_cons_self)

theorem other_field_frame {width : Nat} (bits T : Nat) (suffix dead : List Nat) (c : Cursor) (records : List Entry)
    (tag owner slot : Nat) (hw : 2*bits+2≤width) (hs : ∀ v,v∈suffix → v<2^bits) (hd : ∀ v,v∈dead → v<2^bits)
    (ht : tag≠3) (ho : owner<2^bits) (hv : slot<2^bits) (htime : T+1+suffix.length≤2^width) :
    lookup (meaning (finish width bits T suffix dead) c records).records (PaperWordKeys.pack bits tag owner slot)=
      lookup records (PaperWordKeys.pack bits tag owner slot) := by
  apply writes_frame bits (T+1) suffix dead c records _ hw hs hd _ htime
  intro v he
  have hb : v<2^bits := by
    rcases List.mem_append.mp he with he | he
    · exact hs v he
    · exact hd v he
  exact PaperWordKeys.pack_tag_ne bits tag owner slot 3 0 v ho hv (Nat.two_pow_pos bits) hb ht

theorem correct_mean {width : Nat} (bits T : Nat) (suffix dead : List Nat) (c : Cursor) (records : List Entry)
    (cells : PositionStore.Store Nat) (old : Seed width → State) (hm : ∀ seed,Model seed (old seed) records)
    (hc : ∀ seed,(old seed).cursor=c) (hr : Rep bits records cells) (hw : 2*bits+2≤width)
    (hs : ∀ v,v∈suffix → v<2^bits) (hd : ∀ v,v∈dead → v<2^bits)
    (htime : T+1+suffix.length≤2^width) (hroom : records.length+suffix.length+dead.length<2^(width-2)) :
    let spec := meaning (finish width bits T suffix dead) c records
    (∀ seed,Model seed (run seed (finish width bits T suffix dead) (old seed)).value.2 spec.records) ∧
    Rep bits spec.records (PaperPositionOps.finish cells T suffix dead).cells ∧
    mean (fun seed => units (run seed (finish width bits T suffix dead) (old seed)))≤
      (16*suffix.length+12*dead.length+24+262144*(suffix.length+dead.length+1))*samples width := by
  have ht := finish_meaning bits T suffix dead c records cells hr hw hs hd htime
  have hmets := PaperPositionOps.finish_metrics cells T suffix dead
  have hcalls : (meaning (finish width bits T suffix dead) c records).calls=suffix.length+dead.length := by
    rw [ht.2.1,hmets.2.1,hmets.2.2]
  have hout := PaperRequestMean.correct_mean (by omega : 2≤width) (finish width bits T suffix dead) old c records hm hc
    (by rw [hcalls];omega)
  refine ⟨fun seed => (hout.1 seed).1,ht.1,?_⟩
  simpa only [hcalls,ht.2.2,hmets.1] using hout.2

end DynamicLexBFS.PaperPositionWordProgram
