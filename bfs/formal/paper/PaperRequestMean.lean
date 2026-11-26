module
public import PaperRequestCorrect

@[expose] public section

/-! Expected cost of the same reply-driven client, with ONE retained seed.
Logical branches are derived from executed replies, not supplied traces.
Finite-sum linearity permits correlated layouts and accumulated costs. -/
namespace DynamicLexBFS.PaperRequestMean
open PaperHashBuckets PaperHashChain PaperAffineHash PaperLinearCursor PaperLinearDictionary
open PaperRequestProgram PaperRequestCorrect PaperVerifierMeter

theorem loop_mean {width : Nat} {α : Type} (hw : 2≤width) (program : Program width α)
    (acc : Seed width → Result State) (c : Cursor) (records : List Entry)
    (hm : ∀ seed,Model seed (acc seed).value records) (hc : ∀ seed,(acc seed).value.cursor=c)
    (hr : records.length+(meaning program c records).calls<2^(width-2)) :
    mean (fun seed => units (loop seed program (acc seed)))≤mean (fun seed => units (acc seed))+
      ((meaning program c records).words+262144*((meaning program c records).calls+1))*samples width := by
  induction program generalizing acc c records with
  | halt answer words =>
    have he : (fun seed => units (loop seed (.halt answer words) (acc seed)))=
        (fun seed => units (acc seed)+words+64) := by
      funext seed;simp only [loop,units];omega
    rw [he,mean_add,mean_add,mean_constant,mean_constant]
    simp only [meaning,Nat.zero_add,Nat.mul_one,Nat.add_mul]
    rw [Nat.mul_comm (samples width) words]
    omega
  | ask action words next ih =>
    let anchor := sample width 0 0
    have hs := next_margin action words next c records (hm anchor).words hr
    have hb : c.bits+2≤width := by
      rw [←hc anchor];exact room_bits anchor (acc anchor).value records (hm anchor) hw hs.1
    let nextAcc := fun seed =>
      let out := advance seed (acc seed) action words
      (⟨out.value.1,out.words,out.requests⟩ : Result State)
    have ht : ∀ seed,Model seed (nextAcc seed).value (after records action) ∧
        (nextAcc seed).value.cursor=PaperLinearPolicy.choose c (after records action).length ∧
        (advance seed (acc seed) action words).value.2=reply records action := by
      intro seed
      have hd := step_correct seed (acc seed).value records action (hm seed) (by rw [hc seed];exact hb)
      have hcur : (nextAcc seed).value.cursor=PaperLinearPolicy.choose (acc seed).value.cursor (after records action).length := hd.2.1
      exact ⟨hd.1,by simpa only [hc seed] using hcur,hd.2.2.2⟩
    have hi := ih (reply records action) nextAcc (PaperLinearPolicy.choose c (after records action).length)
      (after records action) (fun seed => (ht seed).1) (fun seed => (ht seed).2.1) hs.2
    have hstep := PaperChildWordCost.execute_mean (fun seed => (acc seed).value) c records action hm hc hb
    have he : (fun seed => units (nextAcc seed))=
        (fun seed => units (acc seed)+units (PaperChildWordProgram.execute seed (acc seed).value action)+words) := by
      funext seed
      simp only [nextAcc,advance,PaperChildWordProgram.execute,units]
      omega
    have hadv : mean (fun seed => units (nextAcc seed))≤mean (fun seed => units (acc seed))+
        (words+131072)*samples width := by
      rw [he,mean_add,mean_add,mean_constant,Nat.mul_comm (samples width) words]
      simp only [Nat.add_mul]
      omega
    have hout : (fun seed => units (loop seed (.ask action words next) (acc seed)))=
        (fun seed => units (loop seed (next (reply records action)) (nextAcc seed))) := by
      funext seed
      simp only [loop]
      rw [(ht seed).2.2]
    rw [hout]
    simp only [meaning,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at hi hadv ⊢
    omega

theorem correct_mean {width : Nat} {α : Type} (hw : 2≤width) (program : Program width α)
    (old : Seed width → State) (c : Cursor) (records : List Entry)
    (hm : ∀ seed,Model seed (old seed) records) (hc : ∀ seed,(old seed).cursor=c)
    (hr : records.length+(meaning program c records).calls<2^(width-2)) :
    (∀ seed,Model seed (run seed program (old seed)).value.2 (meaning program c records).records ∧
      (run seed program (old seed)).value.1=(meaning program c records).answer ∧
      (run seed program (old seed)).value.2.cursor=(meaning program c records).cursor) ∧
    mean (fun seed => units (run seed program (old seed)))≤
      ((meaning program c records).words+262144*((meaning program c records).calls+1))*samples width := by
  refine ⟨?_,?_⟩
  · intro seed
    have ht := loop_correct hw seed program ⟨old seed,0,0⟩ records (hm seed) (by simpa only [hc seed] using hr)
    simpa only [run,hc seed] using ht
  · have ht := loop_mean hw program (fun seed => ⟨old seed,0,0⟩) c records hm hc hr
    have he : (fun seed : Seed width => units (⟨old seed,0,0⟩ : Result State))=(fun _ => 0) := by
      funext seed;rfl
    rw [he,mean_constant] at ht
    simpa only [run,Nat.mul_zero,Nat.zero_add] using ht

theorem initialized_segment {width : Nat} {α : Type} (hw : 2≤width) (fresh : Table)
    (earlier : List (Action width)) (program : Program width α) (hs : PaperLinearHistory.Safe width [] earlier)
    (hr : (PaperHashHistory.finalRecords [] earlier).length+
      (meaning program (PaperLinearHistory.control ⟨0,0⟩ [] earlier) (PaperHashHistory.finalRecords [] earlier)).calls<2^(width-2)) :
    let old := fun seed => (PaperLinearHistory.run seed fresh earlier).value
    let spec := meaning program (PaperLinearHistory.control ⟨0,0⟩ [] earlier) (PaperHashHistory.finalRecords [] earlier)
    (∀ seed,Model seed (run seed program (old seed)).value.2 spec.records ∧
      (run seed program (old seed)).value.1=spec.answer ∧ (run seed program (old seed)).value.2.cursor=spec.cursor) ∧
    mean (fun seed => units (run seed program (old seed)))≤(spec.words+262144*(spec.calls+1))*samples width := by
  have ht := (PaperLinearHistory.initialized_correct_mean hw fresh earlier hs).1
  exact correct_mean hw program (fun seed => (PaperLinearHistory.run seed fresh earlier).value)
    (PaperLinearHistory.control ⟨0,0⟩ [] earlier) (PaperHashHistory.finalRecords [] earlier)
    (fun seed => (ht seed).1) (fun seed => (ht seed).2) hr

end DynamicLexBFS.PaperRequestMean
