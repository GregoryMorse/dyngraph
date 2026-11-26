module
public import PaperChildWordProgram

@[expose] public section

/-! Unconditioned retained-seed mean for the same concrete child clients.
Logical records/actions are common to the seed family; table layouts may
depend on the seed and all previous operations. No independence is assumed
between their internal layouts and the retained random seed. -/
namespace DynamicLexBFS.PaperChildWordCost
open PaperHashBuckets PaperHashChain PaperAffineHash PaperLinearCursor PaperLinearDictionary
open PaperChildWordProgram PaperDictionarySegment PaperVerifierMeter

theorem execute_mean {width : Nat} (old : Seed width → State) (c : Cursor) (records : List Entry)
    (action : Action width) (hm : ∀ seed,Model seed (old seed) records)
    (hc : ∀ seed,(old seed).cursor=c) (hb : c.bits+2≤width) :
    mean (fun seed => units (execute seed (old seed) action))≤131072*samples width := by
  let anchor := sample width 0 0
  have hv : Valid c := by rw [←hc anchor];exact (hm anchor).valid
  have hcap : capacity c=max 1 records.length := by rw [←hc anchor,(hm anchor).cap_eq,(hm anchor).count_eq]
  have hr : ∀ seed,PaperBucketRows.Rows (route c seed) (old seed).table records := by
    intro seed;rw [←hc seed];exact (hm seed).rows
  have ht := step_mean c hv hb (fun seed => (old seed).table) records action hr (hm anchor).words hcap
  have he : (fun seed => units (execute seed (old seed) action))=
      (fun seed => units (PaperLinearDictionary.step c seed (old seed).table records.length action)+128) := by
    funext seed
    simp only [execute,units,hc seed,(hm seed).count_eq,Nat.add_zero]
  rw [he,mean_add,mean_constant]
  omega

theorem clients_mean {width : Nat} (bits : Nat) (old : Seed width → State) (c : Cursor) (records : List Entry)
    (p v : Nat) (handle : Option Nat) (hm : ∀ seed,Model seed (old seed) records)
    (hc : ∀ seed,(old seed).cursor=c) (hb : c.bits+2≤width) :
    mean (fun seed => units (read bits seed (old seed) p v))≤131072*samples width ∧
    mean (fun seed => units (put bits seed (old seed) p v handle))≤131072*samples width :=
  ⟨execute_mean old c records _ hm hc hb,execute_mean old c records _ hm hc hb⟩

theorem initialize_mean {width : Nat} (bits : Nat) (old : Seed width → State) (c : Cursor)
    (records : List Entry) (p : Nat) (hw : 2≤width) (hm : ∀ seed,Model seed (old seed) records)
    (hc : ∀ seed,(old seed).cursor=c) (hr : records.length+2<2^(width-2)) :
    mean (fun seed => units (initOwnerWords bits seed (old seed) p))≤1048576*samples width := by
  have ht := (correct_mean hw old c records (initTrace width bits p) hm hc hr).2
  have he : (fun seed => units (initOwnerWords bits seed (old seed) p))=
      (fun seed => units (segment seed (old seed) (initTrace width bits p))+192) := by
    funext seed
    simp only [initOwnerWords,units,Nat.add_zero]
  rw [he,mean_add,mean_constant]
  change mean (fun seed => units (segment seed (old seed) (initTrace width bits p)))≤131072*(2+1)*samples width at ht
  omega

end DynamicLexBFS.PaperChildWordCost
