module
public import PaperCacheWordSource
public import PaperCertificateWord

@[expose] public section

/-! Actual reply-driven parent/right walks. Fuel is a proof recursion bound;
only node handles, the time threshold and node fields are runtime scalars. -/
namespace DynamicLexBFS.PaperCacheWordWalk
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind

def up (width bits T : Nat) : Nat → Nat → Program width Nat
  | 0,i => .halt i 64
  | fuel+1,i => bind (PaperCertificateWord.read width bits i) (fun found =>
      match found with
      | none => .halt i 64
      | some node => if T≤node.born then charge 64 (up width bits T fuel node.parent) else .halt i 64)

def down (width bits : Nat) : Nat → Nat → Program width Nat
  | 0,i => .halt i 64
  | fuel+1,i => bind (PaperCertificateWord.read width bits i) (fun found =>
      match found with
      | some ⟨_,_,.branch _ _ _ right⟩ => charge 64 (down width bits fuel right)
      | _ => .halt i 64)

theorem up_meaning {width : Nat} (bits T fuel i : Nat) (records : List Entry) (heap : Heap Nat) (c : Cursor)
    (hm : PaperCertificateWord.Rep bits records heap) (hc : PaperCertificateWord.Closed bits heap)
    (hw : 2*bits+3≤width) (hsize : 7≤2^bits) (hi : i<2^bits) (_hT : T<2^bits) :
    let view := meaning (up width bits T fuel i) c records
    let source := PaperActiveCache.ascend heap T fuel i
    view.answer=source.value ∧ view.records=records ∧ view.answer<2^bits ∧
      view.words=source.words+448*source.requests ∧ view.calls=7*source.requests := by
  induction fuel generalizing i c with
  | zero => exact ⟨rfl,rfl,hi,rfl,rfl⟩
  | succ fuel ih =>
    have hr := PaperCertificateWord.read_meaning (width:=width) bits i records heap c hm hw hsize hi
    let cursor := PaperCertificateWord.advance 7 c records.length
    cases hh : heap i with
    | none =>
      simp only [up,meaning_bind,hr,hh,meaning,PaperCacheWordSource.up_step]
      exact ⟨True.intro,True.intro,hi,True.intro,True.intro⟩
    | some node =>
      have hp : node.parent<2^bits := PaperCertificateWord.field_bound bits _ 1 (hc i node hi hh) (by decide)
      by_cases ht : T≤node.born
      · have hs := ih node.parent cursor hp
        simp only [up,meaning_bind,hr,hh,ite_eq_left ht,meaning_charge,PaperCacheWordSource.up_step]
        refine ⟨hs.1,hs.2.1,hs.2.2.1,?_,?_⟩
        · change 448+((meaning (up width bits T fuel node.parent) cursor records).words+64)=
            (PaperActiveCache.ascend heap T fuel node.parent).words+64+448*((PaperActiveCache.ascend heap T fuel node.parent).requests+1)
          have h := hs.2.2.2.1;omega
        · change 7+(meaning (up width bits T fuel node.parent) cursor records).calls=7*((PaperActiveCache.ascend heap T fuel node.parent).requests+1)
          have h := hs.2.2.2.2;omega
      · simp only [up,meaning_bind,hr,hh,ite_eq_right ht,meaning,PaperCacheWordSource.up_step]
        exact ⟨True.intro,True.intro,hi,True.intro,True.intro⟩

theorem down_meaning {width : Nat} (bits fuel i : Nat) (records : List Entry) (heap : Heap Nat) (c : Cursor)
    (hm : PaperCertificateWord.Rep bits records heap) (hc : PaperCertificateWord.Closed bits heap)
    (hw : 2*bits+3≤width) (hsize : 7≤2^bits) (hi : i<2^bits) :
    let view := meaning (down width bits fuel i) c records
    let source := PaperActiveCache.descend heap fuel i
    view.answer=source.value ∧ view.records=records ∧ view.answer<2^bits ∧
      view.words=source.words+448*source.requests ∧ view.calls=7*source.requests := by
  induction fuel generalizing i c with
  | zero => exact ⟨rfl,rfl,hi,rfl,rfl⟩
  | succ fuel ih =>
    have hr := PaperCertificateWord.read_meaning (width:=width) bits i records heap c hm hw hsize hi
    let cursor := PaperCertificateWord.advance 7 c records.length
    cases hh : heap i with
    | none =>
      simp only [down,meaning_bind,hr,hh,meaning,PaperCacheWordSource.down_step]
      exact ⟨True.intro,True.intro,hi,True.intro,True.intro⟩
    | some node =>
      rcases node with ⟨parent,born,data⟩
      cases data with
      | cell cell =>
        simp only [down,meaning_bind,hr,hh,meaning,PaperCacheWordSource.down_step]
        exact ⟨True.intro,True.intro,hi,True.intro,True.intro⟩
      | done v t =>
        simp only [down,meaning_bind,hr,hh,meaning,PaperCacheWordSource.down_step]
        exact ⟨True.intro,True.intro,hi,True.intro,True.intro⟩
      | branch kind time left right =>
        have hp : right<2^bits := PaperCertificateWord.field_bound bits _ 6 (hc i _ hi hh) (by decide)
        have hs := ih right cursor hp
        simp only [down,meaning_bind,hr,hh,meaning_charge,PaperCacheWordSource.down_step]
        refine ⟨hs.1,hs.2.1,hs.2.2.1,?_,?_⟩
        · change 448+((meaning (down width bits fuel right) cursor records).words+64)=
            (PaperActiveCache.descend heap fuel right).words+64+448*((PaperActiveCache.descend heap fuel right).requests+1)
          have h := hs.2.2.2.1;omega
        · change 7+(meaning (down width bits fuel right) cursor records).calls=7*((PaperActiveCache.descend heap fuel right).requests+1)
          have h := hs.2.2.2.2;omega

end DynamicLexBFS.PaperCacheWordWalk
