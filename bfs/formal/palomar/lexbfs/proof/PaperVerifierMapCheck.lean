module
public import PaperVerifierMapInit
public import PaperVerifierMapAgrees
public import PaperVerifierCountFrames

@[expose] public section

/-! The actual complete finite map check: erase queried observed keys,
install supplied rows, compare full key bags, then compare every value.
Expected/observed contents survive scratch counts by derived write frames. -/
namespace DynamicLexBFS.PaperVerifierMapCheck
open PaperHashBuckets PaperHashChain PaperWordKeys PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperVerifierWordTable PaperVerifierWriteScope PaperVerifierMapBasic

def check (width bits tag expectedOwner observedOwner bagOwner : Nat) (domain : List Nat) (rows : List (Nat × Nat)) : Program width Bool :=
  let keys := PaperVerifierMaps.keys rows
  charge (keys.words+64) (bind (PaperVerifierMapInit.sweep width bits tag observedOwner none domain) (fun _ =>
    bind (install width bits tag observedOwner rows) (fun _ =>
      bind (PaperVerifierWordBag.check width bits tag bagOwner keys.value domain) (fun keyOK =>
        bind (PaperVerifierMapAgrees.agrees width bits tag expectedOwner observedOwner domain) (fun valuesOK =>
          .halt (keyOK && valuesOK) 0)))))

theorem check_correct {width : Nat} (bits tag expectedOwner observedOwner bagOwner : Nat)
    (domain : List Nat) (rows : List (Nat × Nat)) (records : List Entry) (c : Cursor) (expected : RawMapCheck.Index Nat Nat)
    (he : Rep bits tag expectedOwner (fun q => q∈domain) records expected)
    (hw : 2*bits+3≤width) (ht : tag<8) (her : expectedOwner<2^bits) (hor : observedOwner<2^bits) (hbr : bagOwner<2^bits)
    (heo : expectedOwner≠observedOwner) (heb : expectedOwner≠bagOwner) (hob : observedOwner≠bagOwner)
    (hd : ∀ q,q∈domain → q<2^bits) (hr : ∀ row,row∈rows → row.1<2^bits ∧ row.2<2^width)
    (hlen : rows.length<2^bits) :
    let view := meaning (check width bits tag expectedOwner observedOwner bagOwner domain rows) c records
    view.answer=(PaperVerifierMaps.check domain expected rows).value ∧
      view.words≤1024*(rows.length+domain.length+1) ∧ view.calls≤8*(rows.length+domain.length+1) := by
  let first := meaning (PaperVerifierMapInit.sweep width bits tag observedOwner none domain) c records
  let second := meaning (install width bits tag observedOwner rows) first.cursor first.records
  let third := meaning (PaperVerifierWordBag.check width bits tag bagOwner (rows.map Prod.fst) domain) second.cursor second.records
  let observed := (PaperVerifierMaps.install (fun _ => none) rows).value
  let last := meaning (PaperVerifierMapAgrees.agrees width bits tag expectedOwner observedOwner domain) third.cursor third.records
  have hi := PaperVerifierMapInit.sweep_correct bits tag observedOwner none domain records c hw ht hor hd (by intro n he';cases he')
  have hs := PaperVerifierMapInit.sweep_writes (width:=width) bits tag observedOwner none domain hw ht hor hd
  have he1 := rep_after_other bits tag expectedOwner tag observedOwner (fun q => q∈domain) _ records c expected he hs her hor hd (Or.inr heo)
  have ho1 : Rep bits tag observedOwner (fun q => q∈domain) first.records (fun _ => none) := by
    intro q hq
    rw [hi.2 q (hd q hq),ite_eq_left hq]
  have hp := install_correct bits tag observedOwner (fun q => q∈domain) rows first.records first.cursor (fun _ => none) ho1 hw ht hor hd hr
  have hpScope := install_writes (width:=width) bits tag observedOwner rows hw ht hor (fun row hrow => (hr row hrow).1)
  have he2 := rep_after_other bits tag expectedOwner tag observedOwner (fun q => q∈domain) _ first.records first.cursor expected he1 hpScope her hor hd (Or.inr heo)
  have hk : ∀ q,q∈rows.map Prod.fst → q<2^bits := by
    intro q hq
    obtain ⟨row,hrow,heq⟩ := List.mem_map.mp hq
    subst q
    exact (hr row hrow).1
  have hb := PaperVerifierWordBag.check_meaning bits tag bagOwner (rows.map Prod.fst) domain second.records second.cursor hw ht hbr hk hd
    (by simpa only [List.length_map] using hlen)
  have hbScope := PaperVerifierCountFrames.bag_writes (width:=width) bits tag bagOwner (rows.map Prod.fst) domain hw ht hbr hk hd
  have he3 := rep_after_other bits tag expectedOwner tag bagOwner (fun q => q∈domain) _ second.records second.cursor expected he2 hbScope her hbr hd (Or.inr heb)
  have ho3 := rep_after_other bits tag observedOwner tag bagOwner (fun q => q∈domain) _ second.records second.cursor observed hp.1 hbScope hor hbr hd (Or.inr hob)
  have hv := PaperVerifierMapAgrees.agrees_correct bits tag expectedOwner observedOwner (fun q => q∈domain) domain third.records third.cursor expected observed
    he3 ho3 hw ht her hor hd (fun q hq => hq)
  simp only [check,PaperVerifierMapSource.keys_exact,meaning_charge,meaning_bind,meaning]
  refine ⟨?_,?_,?_⟩
  · rw [PaperVerifierMapSource.check_value,PaperVerifierMapSource.keys_exact]
    have hkey : third.answer=(PaperVerifierCompare.bagCheck (rows.map Prod.fst) domain).value := hb.1
    have hvalues : last.answer=(PaperVerifierMaps.agrees expected observed domain).value := hv.1
    change (third.answer && last.answer)=_
    rw [hkey,hvalues]
  · change first.words+(second.words+(third.words+(last.words+0)))+(64*(rows.length+1)+64)≤1024*(rows.length+domain.length+1)
    have hw1 : first.words=64*(domain.length+1) := hi.1.1
    have hw2 : second.words=64*(rows.length+1) := hp.2.1
    have hw3 : third.words≤512*(rows.length+domain.length+1) := by simpa only [List.length_map] using hb.2.1
    have hw4 : last.words≤192*domain.length+64 := hv.2.2.1
    omega
  · change first.calls+(second.calls+(third.calls+(last.calls+0)))≤8*(rows.length+domain.length+1)
    have hc1 : first.calls=domain.length := hi.1.2
    have hc2 : second.calls=rows.length := hp.2.2
    have hc3 : third.calls≤4*(rows.length+domain.length+1) := by simpa only [List.length_map] using hb.2.2
    have hc4 : last.calls≤2*domain.length := hv.2.2.2
    omega

theorem check_mean {width : Nat} (bits tag expectedOwner observedOwner bagOwner : Nat)
    (domain : List Nat) (rows : List (Nat × Nat)) (records : List Entry) (c : Cursor) (expected : RawMapCheck.Index Nat Nat)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hm : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (he : Rep bits tag expectedOwner (fun q => q∈domain) records expected)
    (hw : 2*bits+3≤width) (ht : tag<8) (her : expectedOwner<2^bits) (hor : observedOwner<2^bits) (hbr : bagOwner<2^bits)
    (heo : expectedOwner≠observedOwner) (heb : expectedOwner≠bagOwner) (hob : observedOwner≠bagOwner)
    (hd : ∀ q,q∈domain → q<2^bits) (hr : ∀ row,row∈rows → row.1<2^bits ∧ row.2<2^width) (hlen : rows.length<2^bits)
    (hroom : records.length+8*(rows.length+domain.length+1)<2^(width-2)) :
    let p := check width bits tag expectedOwner observedOwner bagOwner domain rows
    let spec := meaning p c records
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
      (run seed p (old seed)).value.1=(PaperVerifierMaps.check domain expected rows).value) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤
        4194304*(rows.length+domain.length+1)*PaperAffineHash.samples width := by
  have hp := check_correct bits tag expectedOwner observedOwner bagOwner domain rows records c expected he hw ht her hor hbr heo heb hob hd hr hlen
  have ht' := PaperRequestMean.correct_mean (by omega : 2≤width) (check width bits tag expectedOwner observedOwner bagOwner domain rows) old c records hm hcursor (by have h := hp.2.2;omega)
  refine ⟨fun seed => ⟨(ht'.1 seed).1,(ht'.1 seed).2.1.trans hp.1⟩,?_⟩
  have hb : (meaning (check width bits tag expectedOwner observedOwner bagOwner domain rows) c records).words+
      262144*((meaning (check width bits tag expectedOwner observedOwner bagOwner domain rows) c records).calls+1)≤
      4194304*(rows.length+domain.length+1) := by
    have hwords := hp.2.1;have hcalls := hp.2.2;omega
  exact Nat.le_trans ht'.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

end DynamicLexBFS.PaperVerifierMapCheck
