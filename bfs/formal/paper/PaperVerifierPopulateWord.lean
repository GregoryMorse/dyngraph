module
public import PaperVerifierPopulateCell

@[expose] public section

/-! Traverse the actual candidate once, writing leaf and nullable-rest
maps. The post-map is derived from executed writes at each constructor. -/
namespace DynamicLexBFS.PaperVerifierPopulateWord
open History CandidateTree PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperVerifierWordTable PaperVerifierPopulateModel

def populate (width bits tag leafOwner restOwner : Nat) : CandidateTree.View Nat → Program width Unit
  | .cell i C => charge 64 (PaperVerifierPopulateCell.install width bits tag leafOwner i C)
  | .done i v _ => charge 64 (bind (write width bits tag leafOwner v (some i)) (fun _ =>
      write width bits tag restOwner v (some 0)))
  | .branch _ k _ _ l r => charge 64 (bind (populate width bits tag leafOwner restOwner l) (fun _ =>
      bind (populate width bits tag leafOwner restOwner r) (fun _ =>
        match k with
        | .pop v => write width bits tag restOwner v (some (PaperVerifierNullable.code (some (root r))))
        | _ => .halt () 0)))

theorem populate_correct {width : Nat} (bits tag leafOwner restOwner : Nat) (h : CandidateTree.View Nat) (leafDomain restDomain : Nat → Prop)
    (records : List Entry) (c : Cursor) (M : CandidatePopulate.Maps Nat) (hm : Rep bits tag leafOwner restOwner leafDomain restDomain records M)
    (hw : 2*bits+3≤width) (ht : tag<8) (hl : leafOwner<2^bits) (hr : restOwner<2^bits) (hne : leafOwner≠restOwner)
    (hd : ∀ q,leafDomain q → q<2^bits) (he : ∀ q,restDomain q → q<2^bits) (hf : Fits bits h) :
    let view := meaning (populate width bits tag leafOwner restOwner h) c records
    Rep bits tag leafOwner restOwner leafDomain restDomain view.records (PaperVerifierCandidate.populate M h).value ∧
      view.words≤512*TreeCompare.weight (forget h) ∧ view.calls≤2*TreeCompare.weight (forget h) := by
  induction h generalizing records c M with
  | cell i C =>
    have hc := PaperVerifierPopulateCell.install_correct bits tag leafOwner restOwner i C leafDomain restDomain records c M hm hw ht hl hr hne hd he hf.1 hf.2
    simp only [populate,meaning_charge]
    refine ⟨?_,?_,?_⟩
    · rw [PaperVerifierPopulateSource.populate_cell];exact hc.1
    · change (meaning (PaperVerifierPopulateCell.install width bits tag leafOwner i C) c records).words+64≤512*(C.length+1)
      have h := hc.2.1;omega
    · change (meaning (PaperVerifierPopulateCell.install width bits tag leafOwner i C) c records).calls≤2*(C.length+1)
      have h := hc.2.2;omega
  | done i v t =>
    let first := meaning (write width bits tag leafOwner v (some i)) c records
    have hl' := leaf_write bits tag leafOwner restOwner v i leafDomain restDomain records c M hm hw ht hl hr hne hd he hf.2 hf.1
    have hr' := rest_write bits tag leafOwner restOwner v none leafDomain restDomain first.records first.cursor
      ⟨RawMapCheck.put M.leaf v i,M.rest⟩ hl' hw ht hl hr hne hd he hf.2 (by intro n hn;cases hn)
    simp only [populate,meaning_charge,meaning_bind,write_meaning]
    refine ⟨?_,by change 64+64+64≤512;decide,by change 1+1≤2;decide⟩
    rw [PaperVerifierPopulateSource.populate_done]
    exact hr'
  | branch i k t cache l r ihl ihr =>
    let first := meaning (populate width bits tag leafOwner restOwner l) c records
    let second := meaning (populate width bits tag leafOwner restOwner r) first.cursor first.records
    let ML := (PaperVerifierCandidate.populate M l).value
    let MR := (PaperVerifierCandidate.populate ML r).value
    have hleft := ihl (records:=records) (c:=c) (M:=M) hm hf.2.2.1
    have hright := ihr (records:=first.records) (c:=first.cursor) (M:=ML) hleft.1 hf.2.2.2
    have hwl : first.words≤512*TreeCompare.weight (forget l) := hleft.2.1
    have hwr : second.words≤512*TreeCompare.weight (forget r) := hright.2.1
    have hcl : first.calls≤2*TreeCompare.weight (forget l) := hleft.2.2
    have hcr : second.calls≤2*TreeCompare.weight (forget r) := hright.2.2
    cases k with
    | root =>
      simp only [populate,meaning_charge,meaning_bind,meaning]
      refine ⟨?_,?_,?_⟩
      · rw [PaperVerifierPopulateSource.populate_branch];exact hright.1
      · change first.words+(second.words+0)+64≤512*(cache.length+1+TreeCompare.weight (forget l)+TreeCompare.weight (forget r));omega
      · change first.calls+(second.calls+0)≤2*(cache.length+1+TreeCompare.weight (forget l)+TreeCompare.weight (forget r));omega
    | hit v =>
      simp only [populate,meaning_charge,meaning_bind,meaning]
      refine ⟨?_,?_,?_⟩
      · rw [PaperVerifierPopulateSource.populate_branch];exact hright.1
      · change first.words+(second.words+0)+64≤512*(cache.length+1+TreeCompare.weight (forget l)+TreeCompare.weight (forget r));omega
      · change first.calls+(second.calls+0)≤2*(cache.length+1+TreeCompare.weight (forget l)+TreeCompare.weight (forget r));omega
    | pop v =>
      have hp := rest_write bits tag leafOwner restOwner v (some (root r)) leafDomain restDomain second.records second.cursor MR hright.1
        hw ht hl hr hne hd he hf.2.1 (by intro n hn;cases hn;exact root_bound bits r hf.2.2.2)
      simp only [populate,meaning_charge,meaning_bind,write_meaning]
      refine ⟨?_,?_,?_⟩
      · rw [PaperVerifierPopulateSource.populate_branch];exact hp
      · change first.words+(second.words+64)+64≤512*(cache.length+1+TreeCompare.weight (forget l)+TreeCompare.weight (forget r));omega
      · change first.calls+(second.calls+1)≤2*(cache.length+1+TreeCompare.weight (forget l)+TreeCompare.weight (forget r));omega

end DynamicLexBFS.PaperVerifierPopulateWord
