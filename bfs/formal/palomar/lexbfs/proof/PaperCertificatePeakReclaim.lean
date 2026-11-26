module
public import PaperCertificatePeakGrow

@[expose] public section

/-! D4: destructive clear/collapse never increases actual node presence.
The proof covers all recursive intermediate stores, not just the live root. -/
namespace DynamicLexBFS.PaperCertificatePeakReclaim
open History CertificateHeap PaperCertificatePeakProgram PaperCertificatePeakBasic

theorem erase (limit i : Nat) (state : CertificateReclaim.Stores Nat) (data : Data Nat)
    (bound : bounded ⟨state.heap,limit⟩) :
    bounded ⟨(CertificateReclaim.eraseRoot state i data).heap,limit⟩ ∧
      subset ⟨(CertificateReclaim.eraseRoot state i data).heap,limit⟩ ⟨state.heap,limit⟩ := by
  have sub : subset ⟨(CertificateReclaim.eraseRoot state i data).heap,limit⟩ ⟨state.heap,limit⟩:=by
    cases data <;> exact erase_support state.heap i
  exact ⟨bounded_subset ⟨(CertificateReclaim.eraseRoot state i data).heap,limit⟩ ⟨state.heap,limit⟩ rfl sub bound,sub⟩

theorem clear (limit fuel i : Nat) (state : CertificateReclaim.Stores Nat)
    (bound : bounded ⟨state.heap,limit⟩) :
    bounded ⟨(CertificateReclaim.clear fuel i state).1.heap,limit⟩ ∧
      subset ⟨(CertificateReclaim.clear fuel i state).1.heap,limit⟩ ⟨state.heap,limit⟩ ∧
      Below (PaperCertificatePeakProgram.clear limit fuel i state) ⟨state.heap,limit⟩ := by
  induction fuel generalizing i state with
  | zero => exact ⟨bound,subset_refl _,below_single _ bound⟩
  | succ fuel ih =>
    cases found : state.heap i with
    | none =>
      simpa only [CertificateReclaim.clear,PaperCertificatePeakProgram.clear,found] using
        And.intro bound (And.intro (subset_refl ⟨state.heap,limit⟩) (below_single ⟨state.heap,limit⟩ bound))
    | some node =>
      have leaf (kind : Data Nat) (value : node.data=kind)
          (notBranch : ∀ k t l r,kind≠Data.branch k t l r) :
          bounded ⟨(CertificateReclaim.clear (fuel+1) i state).1.heap,limit⟩ ∧
            subset ⟨(CertificateReclaim.clear (fuel+1) i state).1.heap,limit⟩ ⟨state.heap,limit⟩ ∧
            Below (PaperCertificatePeakProgram.clear limit (fuel+1) i state) ⟨state.heap,limit⟩:=by
        have removed:=erase limit i state kind bound
        have below : Below [⟨state.heap,limit⟩,⟨(CertificateReclaim.eraseRoot state i kind).heap,limit⟩] ⟨state.heap,limit⟩:=by
          intro point member
          simp only [List.mem_cons,List.not_mem_nil,or_false] at member
          rcases member with rfl | rfl
          · exact ⟨bound,Nat.le_refl _,subset_refl _⟩
          · exact ⟨removed.1,Nat.le_refl _,removed.2⟩
        cases kind with
        | cell c => simpa only [CertificateReclaim.clear,PaperCertificatePeakProgram.clear,found,value] using And.intro removed.1 (And.intro removed.2 below)
        | done v t => simpa only [CertificateReclaim.clear,PaperCertificatePeakProgram.clear,found,value] using And.intro removed.1 (And.intro removed.2 below)
        | branch k t l r => exact False.elim (notBranch k t l r rfl)
      cases data : node.data with
      | cell c => exact leaf (.cell c) data (by intro k t l r h;cases h)
      | done v t => exact leaf (.done v t) data (by intro k t l r h;cases h)
      | branch k t left right =>
        let l:=(CertificateReclaim.clear fuel left state).1
        let r:=(CertificateReclaim.clear fuel right l).1
        have first:=ih left state bound
        have second:=ih right l first.1
        have last:=erase limit i r node.data second.1
        have rSub : subset ⟨r.heap,limit⟩ ⟨state.heap,limit⟩:=subset_trans _ _ _ second.2.1 first.2.1
        have finalSub : subset ⟨(CertificateReclaim.eraseRoot r i node.data).heap,limit⟩ ⟨state.heap,limit⟩:=subset_trans _ _ _ last.2 rSub
        have firstBelow:=first.2.2
        have secondBelow:=below_extend _ ⟨l.heap,limit⟩ ⟨state.heap,limit⟩ second.2.2 ⟨Nat.le_refl _,bound,first.2.1⟩
        have finalBelow : Below [⟨(CertificateReclaim.eraseRoot r i node.data).heap,limit⟩] ⟨state.heap,limit⟩:=by
          intro point member
          have same:=List.mem_singleton.mp member
          subst point
          exact ⟨last.1,Nat.le_refl _,finalSub⟩
        simp only [data] at last finalSub finalBelow
        simp only [CertificateReclaim.clear,PaperCertificatePeakProgram.clear,found,data]
        refine ⟨last.1,finalSub,?_⟩
        exact below_append [⟨state.heap,limit⟩] _ _ (below_single _ bound)
          (below_append _ _ _ (below_append _ _ _ firstBelow secondBelow) finalBelow)

theorem collapse (state : CollapseView.State Nat) (target : Nat)
    (bound : CertificateRecord.StoreBound (CollapseView.certificate state)) :
    CertificateRecord.StoreBound (CollapseView.certificate (CollapseView.collapse state target).1) ∧
      subset (observe (CollapseView.certificate (CollapseView.collapse state target).1)) (observe (CollapseView.certificate state)) ∧
      Below (PaperCertificatePeakProgram.collapse state target) (observe (CollapseView.certificate state)) := by
  cases found : state.stores.heap target with
  | none =>
    simpa only [CollapseView.collapse,CertificateCollapse.collapse,found,CollapseView.certificate,CollapseStore.record,
      PaperCertificatePeakProgram.collapse] using
      And.intro bound (And.intro (subset_refl (observe (CollapseView.certificate state))) (below_single (observe (CollapseView.certificate state)) bound))
  | some node =>
    have cleared:=clear state.nextNode state.nextNode target state.stores bound
    let mid:=(CertificateReclaim.clear state.nextNode target state.stores).1
    have sub : subset (observe (CollapseView.certificate (CollapseView.collapse state target).1)) (observe (CollapseView.certificate state)):=by
      intro i hit
      simp only [observe,CollapseView.certificate,CollapseStore.record,CollapseView.collapse,CertificateCollapse.collapse,found] at hit
      change (write mid.heap target (some ⟨node.parent,node.born,.cell state.nextSlot⟩) i).isSome=true at hit
      have localHit:=(CertificateFootprint.write_present mid.heap target i _).mp hit
      rcases localHit with h | h
      · subst i;simp only [observe,CollapseView.certificate,CollapseStore.record,found,Option.isSome_some]
      · exact cleared.2.1 i h
    have sameLimit : (observe (CollapseView.certificate (CollapseView.collapse state target).1)).limit=
        (observe (CollapseView.certificate state)).limit:=rfl
    have finalBound:=bounded_subset _ _ sameLimit sub bound
    refine ⟨finalBound,sub,?_⟩
    simp only [PaperCertificatePeakProgram.collapse,found]
    refine below_append _ _ _ cleared.2.2 ?_
    intro point member
    have same:=List.mem_singleton.mp member
    subst point
    exact ⟨finalBound,by rw [sameLimit];exact Nat.le_refl _,sub⟩

theorem collect (rows : List (Nat × List Nat)) (state : CollapseView.State Nat)
    (bound : CertificateRecord.StoreBound (CollapseView.certificate state)) :
    CertificateRecord.StoreBound (CollapseView.certificate (CutCollect.execute rows state).state) ∧
      subset (observe (CollapseView.certificate (CutCollect.execute rows state).state)) (observe (CollapseView.certificate state)) ∧
      Below (PaperCertificatePeakProgram.collect rows state) (observe (CollapseView.certificate state)) := by
  induction rows generalizing state with
  | nil => exact ⟨bound,subset_refl _,below_single _ bound⟩
  | cons row rest ih =>
    rcases row with ⟨target,members⟩
    have first:=collapse state target bound
    have tail:=ih (CollapseView.collapse state target).1 first.1
    have sub:=subset_trans _ _ _ tail.2.1 first.2.1
    refine ⟨tail.1,sub,?_⟩
    exact below_append _ _ _ first.2.2 (below_extend _ (observe (CollapseView.certificate (CollapseView.collapse state target).1))
      (observe (CollapseView.certificate state)) tail.2.2 ⟨Nat.le_refl _,bound,first.2.1⟩)

end DynamicLexBFS.PaperCertificatePeakReclaim
