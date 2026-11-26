module
public import PaperVerifierRecordedWord

@[expose] public section

namespace DynamicLexBFS.PaperVerifierRecordedMean
open History Completion PaperHashBuckets PaperLinearCursor PaperRequestProgram
open PaperVerifierRecordedDomain PaperVerifierRecordedWord

def fresh : PaperLinearDictionary.State := ⟨⟨0,0⟩,fun _ => [],0⟩

theorem fresh_model {width : Nat} (seed : PaperAffineHash.Seed width) : PaperLinearDictionary.Model seed fresh [] := by
  refine ⟨by change 0<1;decide,rfl,rfl,?_,?_⟩
  · intro b;exact List.Perm.refl []
  · exact ⟨List.nodup_nil,by intro entry he;cases he⟩

theorem check_mean {width : Nat} (bits : Nat) (graph : PaperRecordingWordGraph.Graph)
    (E : Nat → Nat → Bool) (succ : Nat → List Nat) (r : Nat) (V order : List Nat) (C : CandidateCertificate.Input Nat) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hm : ∀ seed,PaperLinearDictionary.Model seed (old seed) []) (hcursor : ∀ seed,(old seed).cursor=c)
    (hr : r∈V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w,w∈succ v ↔ E v w=true) (hs : ∀ v,(succ v).Nodup)
    (hg : PaperRecordingWordGraph.Rep bits graph succ) (hw : 2*bits+4≤width) (hb : 10≤bits)
    (hv : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v) (hf : InputFits width bits C)
    (hmargin : 64*volume E V order C<2^bits) :
    let p := check width bits graph r V order C
    let spec := meaning p c []
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
      (run seed p (old seed)).value.1=(PaperRecordedVerifier.check succ r V order C).value) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤
        68719476736*volume E V order C*PaperAffineHash.samples width := by
  have hp := check_correct bits graph E succ r V order C c hr hn hc ho ha hs hg hw hb hv hf hmargin
  have hroom := room_from_margin width bits (volume E V order C) hw hb hmargin
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) (check width bits graph r V order C) old c [] hm hcursor
    (by have h := hp.2.2;change 0+_ < _;omega)
  refine ⟨fun seed => ⟨(ht.1 seed).1,(ht.1 seed).2.1.trans hp.1⟩,?_⟩
  have hn' : 1≤volume E V order C := by unfold volume;omega
  have hbudget : (meaning (check width bits graph r V order C) c []).words+
      262144*((meaning (check width bits graph r V order C) c []).calls+1)≤68719476736*volume E V order C := by
    have hwords := hp.2.1;have hcalls := hp.2.2;omega
  exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hbudget)

theorem check_fresh_mean {width : Nat} (bits : Nat) (graph : PaperRecordingWordGraph.Graph)
    (E : Nat → Nat → Bool) (succ : Nat → List Nat) (r : Nat) (V order : List Nat) (C : CandidateCertificate.Input Nat)
    (hr : r∈V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w,w∈succ v ↔ E v w=true) (hs : ∀ v,(succ v).Nodup)
    (hg : PaperRecordingWordGraph.Rep bits graph succ) (hw : 2*bits+4≤width) (hb : 10≤bits)
    (hv : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v) (hf : InputFits width bits C)
    (hmargin : 64*volume E V order C<2^bits) :
    let p := check width bits graph r V order C
    (∀ seed,(run seed p fresh).value.1=(PaperRecordedVerifier.check succ r V order C).value) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p fresh))≤
        68719476736*volume E V order C*PaperAffineHash.samples width := by
  have ht := check_mean bits graph E succ r V order C ⟨0,0⟩ (fun _ => fresh) fresh_model (fun _ => rfl)
    hr hn hc ho ha hs hg hw hb hv hf hmargin
  exact ⟨fun seed => (ht.1 seed).2,ht.2⟩

theorem promised_mean {width : Nat} (bits : Nat) (graph : PaperRecordingWordGraph.Graph)
    (E : Nat → Nat → Bool) (succ : Nat → List Nat) (r : Nat) (V order : List Nat) (C : CandidateCertificate.Input Nat) (K : Nat)
    (hr : r∈V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w,w∈succ v ↔ E v w=true) (hs : ∀ v,(succ v).Nodup)
    (hg : PaperRecordingWordGraph.Rep bits graph succ) (hw : 2*bits+4≤width) (hb : 10≤bits)
    (hv : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v) (hf : InputFits width bits C)
    (hmargin : 64*volume E V order C<2^bits)
    (hweight : TreeCompare.weight (CandidateTree.forget C.tree)≤K*(V.length+Size.arcs E V+1))
    (hmaps : C.leaf.length+C.rest.length+C.residue.length≤K*(V.length+Size.arcs E V+1)) :
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed (check width bits graph r V order C) fresh))≤
      68719476736*((2*K+6)*(V.length+Size.arcs E V+1))*PaperAffineHash.samples width := by
  have ht := (check_fresh_mean bits graph E succ r V order C hr hn hc ho ha hs hg hw hb hv hf hmargin).2
  exact Nat.le_trans ht (Nat.mul_le_mul_right (PaperAffineHash.samples width)
    (Nat.mul_le_mul_left 68719476736 (promised_volume E r V order C K hr hn ho hweight hmaps)))

end DynamicLexBFS.PaperVerifierRecordedMean
