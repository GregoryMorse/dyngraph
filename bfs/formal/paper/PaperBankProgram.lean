module
public import PaperRequestBind
public import PaperTreeWordState

@[expose] public section

/-! D2 / LEX:thm:complexity and LEX:complexity:probability. Composition
of existing clients across four retained-seed dictionary banks. This is an
operation-sequencing law, not a new dictionary or per-field encoding. The
finite bank selector denotes four RAM fields; updates and dispatch are paid.
All syntax, logical records and observed counters are proof data. -/
namespace DynamicLexBFS.PaperBankProgram
open PaperHashBuckets PaperLinearCursor PaperVerifierMeter

inductive Bank where
  | certificate | done | outgoing | incoming
  deriving DecidableEq

abbrev Stores := Bank → PaperLinearDictionary.State
abbrev Records := Bank → List Entry
abbrev Cursors := Bank → Cursor

def put {α : Type} (store : Bank → α) (bank : Bank) (value : α) : Bank → α :=
  fun key => if key=bank then value else store key

def Models {width : Nat} (seed : PaperAffineHash.Seed width) (stores : Stores)
    (records : Records) (cursors : Cursors) : Prop :=
  ∀ bank,PaperLinearDictionary.Model seed (stores bank) (records bank) ∧ (stores bank).cursor=cursors bank

def Room (width : Nat) (records : Records) (budget : Nat) : Prop :=
  ∀ bank,(records bank).length+budget<2^(width-2)

theorem put_same {α : Type} (store : Bank → α) (bank : Bank) : put store bank (store bank)=store := by
  funext key
  by_cases he : key=bank
  · subst key;simp only [put,ite_true]
  · simp only [put,ite_eq_right he]

inductive Program (width : Nat) (α : Type) : Type 1 where
  | halt (answer : α) (words : Nat)
  | call {β : Type} (bank : Bank) (client : PaperRequestProgram.Program width β)
      (words : Nat) (next : β → Program width α)

structure View (α : Type) where
  answer : α
  records : Records
  cursors : Cursors
  words : Nat
  calls : Nat

def meaning {width : Nat} {α : Type} : Program width α → Records → Cursors → View α
  | .halt answer words,records,cursors => ⟨answer,records,cursors,words,0⟩
  | .call bank client words next,records,cursors =>
    let first := PaperRequestProgram.meaning client (cursors bank) (records bank)
    let tail := meaning (next first.answer) (put records bank first.records) (put cursors bank first.cursor)
    ⟨tail.answer,tail.records,tail.cursors,first.words+tail.words+words+128,first.calls+tail.calls+1⟩

def run {width : Nat} {α : Type} (seed : PaperAffineHash.Seed width) :
    Program width α → Stores → Result (α × Stores)
  | .halt answer words,old => ⟨(answer,old),words+64,0⟩
  | .call bank client words next,old =>
    let first := PaperRequestProgram.run seed client (old bank)
    let tail := run seed (next first.value.1) (put old bank first.value.2)
    ⟨tail.value,units first+units tail+words+128,0⟩

def lift {width : Nat} {α : Type} (bank : Bank) (client : PaperRequestProgram.Program width α) : Program width α :=
  .call bank client 0 (fun answer => .halt answer 0)

def charge {width : Nat} {α : Type} (extra : Nat) : Program width α → Program width α
  | .halt answer words => .halt answer (words+extra)
  | .call bank client words next => .call bank client (words+extra) next

def bind {width : Nat} {α β : Type} : Program width α → (α → Program width β) → Program width β
  | .halt answer words,next => charge words (next answer)
  | .call bank client words next,cont => .call bank client words (fun answer => bind (next answer) cont)

theorem meaning_lift {width : Nat} {α : Type} (bank : Bank) (client : PaperRequestProgram.Program width α)
    (records : Records) (cursors : Cursors) :
    meaning (lift bank client) records cursors=
      let first := PaperRequestProgram.meaning client (cursors bank) (records bank)
      ⟨first.answer,put records bank first.records,put cursors bank first.cursor,first.words+128,first.calls+1⟩ := by
  simp only [lift,meaning,Nat.add_zero]

theorem meaning_charge {width : Nat} {α : Type} (extra : Nat) (program : Program width α)
    (records : Records) (cursors : Cursors) :
    meaning (charge extra program) records cursors=
      let out := meaning program records cursors
      ⟨out.answer,out.records,out.cursors,out.words+extra,out.calls⟩ := by
  cases program with
  | halt answer words => rfl
  | call bank client words next => simp only [charge,meaning];congr 1;omega

theorem meaning_bind {width : Nat} {α β : Type} (program : Program width α) (next : α → Program width β)
    (records : Records) (cursors : Cursors) :
    meaning (bind program next) records cursors=
      let first := meaning program records cursors
      let last := meaning (next first.answer) first.records first.cursors
      ⟨last.answer,last.records,last.cursors,first.words+last.words,first.calls+last.calls⟩ := by
  induction program generalizing records cursors with
  | halt answer words => simp only [bind,meaning_charge,meaning];congr 1 <;> omega
  | call bank client words cont ih =>
    simp only [bind,meaning]
    rw [ih (PaperRequestProgram.meaning client (cursors bank) (records bank)).answer]
    dsimp only
    congr 1 <;> omega

theorem correct_mean {width : Nat} {α : Type} (hw : 2≤width) (program : Program width α)
    (old : PaperAffineHash.Seed width → Stores) (records : Records) (cursors : Cursors)
    (hold : ∀ seed,Models seed (old seed) records cursors)
    (room : Room width records (meaning program records cursors).calls) :
    let spec := meaning program records cursors
    (∀ seed,Models seed (run seed program (old seed)).value.2 spec.records spec.cursors ∧
      (run seed program (old seed)).value.1=spec.answer) ∧
    (∀ bank,(spec.records bank).length≤(records bank).length+spec.calls) ∧
    PaperAffineHash.mean (fun seed => units (run seed program (old seed)))≤
      (spec.words+262144*(spec.calls+1))*PaperAffineHash.samples width := by
  induction program generalizing old records cursors with
  | halt answer words =>
    refine ⟨fun seed => ⟨hold seed,rfl⟩,fun bank => Nat.le_refl _,?_⟩
    change PaperAffineHash.mean (fun _ : PaperAffineHash.Seed width => words+64)≤_
    rw [PaperAffineHash.mean_constant,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by change words+64≤words+262144;omega)
  | @call β bank client words next ih =>
    let first := PaperRequestProgram.meaning client (cursors bank) (records bank)
    let nr := put records bank first.records
    let nc := put cursors bank first.cursor
    let tail := meaning (next first.answer) nr nc
    have margin : (records bank).length+first.calls<2^(width-2) := by
      have h := room bank
      change (records bank).length+(first.calls+tail.calls+1)<2^(width-2) at h
      omega
    have ran := PaperRequestMean.correct_mean hw client (fun seed => old seed bank) (cursors bank) (records bank)
      (fun seed => (hold seed bank).1) (fun seed => (hold seed bank).2) margin
    have growth := PaperTreeWordState.client_growth client (cursors bank) (records bank)
      (hold (PaperAffineHash.sample width 0 0) bank).1.words
    let after := fun seed => put (old seed) bank (PaperRequestProgram.run seed client (old seed bank)).value.2
    have afterModels : ∀ seed,Models seed (after seed) nr nc := by
      intro seed key
      by_cases he : key=bank
      · subst key
        exact ⟨by simpa only [after,nr,put,ite_true] using (ran.1 seed).1,
          by simpa only [after,nc,put,ite_true] using (ran.1 seed).2.2⟩
      · simpa only [after,nr,nc,put,ite_eq_right he] using hold seed key
    have afterRoom : Room width nr tail.calls := by
      intro key
      have h := room key
      change (records key).length+(first.calls+tail.calls+1)<2^(width-2) at h
      by_cases he : key=bank
      · subst key
        simp only [nr,put,ite_true]
        change first.records.length+tail.calls<2^(width-2)
        change first.records.length≤(records bank).length+first.calls at growth
        omega
      · change (if key=bank then first.records else records key).length+tail.calls<2^(width-2)
        rw [ite_eq_right he]
        omega
    have rest := ih first.answer after nr nc afterModels afterRoom
    have execution : ∀ seed,run seed (.call bank client words next) (old seed)=
        ⟨(run seed (next first.answer) (after seed)).value,
          units (PaperRequestProgram.run seed client (old seed bank))+
            units (run seed (next first.answer) (after seed))+words+128,0⟩ := by
      intro seed
      let executed := PaperRequestProgram.run seed client (old seed bank)
      change (⟨(run seed (next executed.value.1) (after seed)).value,
        units executed+units (run seed (next executed.value.1) (after seed))+words+128,0⟩ : Result (α×Stores))=_
      have reply : executed.value.1=first.answer := (ran.1 seed).2.1
      rw [reply]
    refine ⟨?_,?_,?_⟩
    · intro seed
      rw [execution seed]
      exact rest.1 seed
    · intro key
      have last := rest.2.1 key
      by_cases he : key=bank
      · subst key
        change (tail.records bank).length≤(records bank).length+(first.calls+tail.calls+1)
        simp only [nr,put,ite_true] at last
        change (tail.records bank).length≤first.records.length+tail.calls at last
        change first.records.length≤(records bank).length+first.calls at growth
        omega
      · change (tail.records key).length≤(records key).length+(first.calls+tail.calls+1)
        change (tail.records key).length≤(if key=bank then first.records else records key).length+tail.calls at last
        rw [ite_eq_right he] at last
        omega
    · have cost : (fun seed => units (run seed (.call bank client words next) (old seed)))=
          (fun seed => units (PaperRequestProgram.run seed client (old seed bank))+
            units (run seed (next first.answer) (after seed))+(words+128)) := by
        funext seed;rw [execution seed];simp only [units];omega
      rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add ran.2 rest.2.2) (Nat.le_refl _)) ?_
      rw [Nat.mul_comm (PaperAffineHash.samples width) (words+128),←Nat.add_mul,←Nat.add_mul]
      apply Nat.mul_le_mul_right
      change first.words+262144*(first.calls+1)+(tail.words+262144*(tail.calls+1))+(words+128)≤
        first.words+tail.words+words+128+262144*(first.calls+tail.calls+1+1)
      omega

end DynamicLexBFS.PaperBankProgram
