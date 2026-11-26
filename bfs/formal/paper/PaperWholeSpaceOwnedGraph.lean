module
public import PaperWholeSpaceCanonicalRows
public import PaperRawHistoryModel

@[expose] public section

/-! LEX:complexity:certificate_space. Realize the canonical graph inputs
as actual stable hash dictionaries. Their semantic graph and its row
order are unchanged, and the two initial cursors are independent of the
retained seed. The representation is an input witness for the certificate
execution, so input padding is outside that execution's owned storage. -/
namespace DynamicLexBFS.PaperWholeSpaceGraphInventory
open PaperHashBuckets PaperHashChain PaperAffineHash PaperLinearCursor PaperBankProgram PaperGraphSupport

def growCursor : Nat → Cursor
  | 0 => ⟨0,0⟩
  | n+1 => grow (growCursor n)

private theorem growCursor_valid (n : Nat) : Valid (growCursor n) := by
  induction n with
  | zero => change 0<1; decide
  | succ n valid => exact valid_grow _ valid

private theorem growCursor_capacity (n : Nat) : capacity (growCursor n) = n+1 := by
  induction n with
  | zero => rfl
  | succ n size => simp only [growCursor,capacity_grow,size]

def cursorFor (records : List Entry) : Cursor := growCursor (records.length-1)

def bucketsFor {width : Nat} (seed : Seed width) (records : List Entry) : PaperLinearDictionary.State :=
  let c := cursorFor records
  ⟨c,fun b => records.filter fun entry => decide (route c seed entry.1 = b),records.length⟩

theorem buckets_model {width : Nat} (seed : Seed width) (records : List Entry)
    (wf : PaperHashHistory.WellFormed width records) :
    PaperLinearDictionary.Model seed (bucketsFor seed records) records := by
  refine ⟨growCursor_valid _,?_,rfl,fun _ => List.Perm.refl _,wf⟩
  change capacity (growCursor (records.length-1))=max 1 records.length
  rw [growCursor_capacity]
  omega

noncomputable def ownedRecords (bits : Nat) (V : List Nat) (input : Records) : Records
  | .outgoing => canonical bits V (input .outgoing)
  | .incoming => canonical bits V (input .incoming)
  | _ => []

theorem owned_graph_inputs {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (V : List Nat)
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model E graph) (support : Support E V)
    (input : Records) (old : Seed width → Stores)
    (initial : ∀ seed bank, bank=.outgoing ∨ bank=.incoming → PaperLinearDictionary.Model seed (old seed bank) (input bank))
    (out : PaperRowWordModel.Rep bits (input .outgoing) graph.outgoing)
    (inc : PaperRowWordModel.Rep bits (input .incoming) graph.incoming) :
    let records := ownedRecords bits V input
    let cursors := fun bank => cursorFor (records bank)
    let stores := fun (seed : Seed width) bank => bucketsFor seed (records bank)
    (∀ seed bank, PaperLinearDictionary.Model seed (stores seed bank) (records bank) ∧ (stores seed bank).cursor=cursors bank) ∧
    (∀ bank, (records bank).length≤(input bank).length) ∧
    PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing ∧
    PaperRowWordModel.Rep bits (records .incoming) graph.incoming ∧
    OnlyRows bits V (records .outgoing) ∧ OnlyRows bits V (records .incoming) := by
  let sample := PaperAffineHash.sample width 0 0
  have outWf := (initial sample .outgoing (Or.inl rfl)).words
  have inWf := (initial sample .incoming (Or.inr rfl)).words
  have reversed : Support (fun x y => E y x) V := by
    intro x y edge
    exact ⟨(support y x edge).2,(support y x edge).1⟩
  have all (bank : Bank) : PaperHashHistory.WellFormed width (ownedRecords bits V input bank) := by
    cases bank with
    | certificate => exact ⟨List.nodup_nil,by intro entry present; cases present⟩
    | done => exact ⟨List.nodup_nil,by intro entry present; cases present⟩
    | outgoing => exact canonical_words width bits V _ outWf
    | incoming => exact canonical_words width bits V _ inWf
  refine ⟨fun seed bank => ⟨buckets_model seed _ (all bank),rfl⟩,?_,
    canonical_rep bits V _ graph.outgoing E support out hg.1 outWf.1,
    canonical_rep bits V _ graph.incoming _ reversed inc hg.2 inWf.1,
    canonical_domain bits V _,canonical_domain bits V _⟩
  intro bank
  cases bank with
  | certificate => exact Nat.zero_le _
  | done => exact Nat.zero_le _
  | outgoing => exact List.length_filter_le _ _
  | incoming => exact List.length_filter_le _ _

end DynamicLexBFS.PaperWholeSpaceGraphInventory
