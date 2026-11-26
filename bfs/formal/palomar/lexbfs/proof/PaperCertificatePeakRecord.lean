module
public import PaperCertificatePeakBasic

@[expose] public section

/-! D4: all intermediate writes of actual constant-size recordings.
The complete old store bound is preserved; no detached record is omitted. -/
namespace DynamicLexBFS.PaperCertificatePeakRecord
open History CertificateHeap PaperCertificatePeakProgram PaperCertificatePeakBasic

theorem fork_presence (state : CertificateRecord.State Nat) (target : Nat) (kind : Kind Nat) (time : Nat)
    (left right : CertificateRecord.Child Nat) (old : Node Nat) (found : state.heap target=some old) (i : Nat) :
    ((CertificateRecord.fork state target kind time left right).1.heap i).isSome=true ↔
      (state.heap i).isSome=true ∨ i=state.next ∨ i=state.next+1 := by
  rw [CertificateFootprint.fork_present state target kind time left right old found i]
  constructor
  · intro hit
    rcases hit with h | h | h | h
    · subst i;exact Or.inl (by simp [found])
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · intro hit
    rcases hit with h | h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

theorem fork_growth (state : CertificateRecord.State Nat) (target : Nat) (kind : Kind Nat) (time : Nat)
    (left right : CertificateRecord.Child Nat) (bound : CertificateRecord.StoreBound state) :
    Growth (observe state) (observe (CertificateRecord.fork state target kind time left right).1) ∧
      Below (fork state target kind time left right) (observe (CertificateRecord.fork state target kind time left right).1) := by
  cases found : state.heap target with
  | none =>
    simp only [CertificateRecord.fork,found,PaperCertificatePeakProgram.fork]
    exact ⟨growth_refl _ bound,below_single _ bound⟩
  | some old =>
    let first:=write state.heap state.next (some ⟨target,time,CertificateRecord.childData left⟩)
    let second:=write first (state.next+1) (some ⟨target,time,CertificateRecord.childData right⟩)
    let final:=(CertificateRecord.fork state target kind time left right).1
    have next : final.next=state.next+2:=by simp only [final,CertificateRecord.fork,found]
    have targetBound:=present_before state bound target (by simp [found])
    have wider : bounded ⟨state.heap,state.next+2⟩:=bounded_weaken state.heap state.next (state.next+2) bound (by omega)
    have firstBound : bounded ⟨first,state.next+2⟩:=some_write_bound _ _ _ _ wider (by omega)
    have secondBound : bounded ⟨second,state.next+2⟩:=some_write_bound _ _ _ _ firstBound (by omega)
    have lastBound:=some_write_bound second (state.next+2) target ⟨old.parent,old.born,.branch kind time state.next (state.next+1)⟩ secondBound (by change target<state.next+2;omega)
    have finalBound : bounded (observe final):=by
      simpa only [final,CertificateRecord.fork,found,observe,first,second] using lastBound
    have support : subset (observe state) (observe final):=by
      intro i hit
      exact (fork_presence state target kind time left right old found i).mpr (Or.inl hit)
    have growth : Growth (observe state) (observe final):=⟨by change state.next≤final.next;rw [next];omega,finalBound,support⟩
    refine ⟨growth,?_⟩
    intro point member
    simp only [PaperCertificatePeakProgram.fork,found,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact ⟨bound,growth.limit,support⟩
    · refine ⟨firstBound,by change state.next+2≤final.next;rw [next];exact Nat.le_refl _,?_⟩
      intro i hit
      apply (fork_presence state target kind time left right old found i).mpr
      have before:=(CertificateFootprint.write_present state.heap state.next i _).mp hit
      rcases before with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · refine ⟨secondBound,by change state.next+2≤final.next;rw [next];exact Nat.le_refl _,?_⟩
      intro i hit
      apply (fork_presence state target kind time left right old found i).mpr
      have current:=(CertificateFootprint.write_present first (state.next+1) i _).mp hit
      rcases current with h | h
      · exact Or.inr (Or.inr h)
      · have before:=(CertificateFootprint.write_present state.heap state.next i _).mp h
        rcases before with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
    · exact ⟨finalBound,Nat.le_refl _,subset_refl _⟩

theorem fork_count (state : CertificateRecord.State Nat) (target : Nat) (kind : Kind Nat) (time : Nat)
    (left right : CertificateRecord.Child Nat) (bound : CertificateRecord.StoreBound state) :
    (CertificateFootprint.allocated (CertificateRecord.fork state target kind time left right).1).length≤
      (CertificateFootprint.allocated state).length+2 := by
  cases found : state.heap target with
  | none => simp only [CertificateRecord.fork,found];omega
  | some old =>
    let after:=(CertificateRecord.fork state target kind time left right).1
    have subset : CertificateFootprint.allocated after ⊆ CertificateFootprint.allocated state++[state.next,state.next+1]:=by
      intro i member
      have hit:=(List.mem_filter.mp member).2
      rcases (fork_presence state target kind time left right old found i).mp hit with h | h | h
      · apply List.mem_append_left
        exact List.mem_filter.mpr ⟨List.mem_range.mpr (present_before state bound i h),h⟩
      · apply List.mem_append_right;exact List.mem_cons.mpr (Or.inl h)
      · apply List.mem_append_right;exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr h))
    have unique : (CertificateFootprint.allocated after).Nodup:=(List.nodup_range).filter _
    have result:=unique.length_le_of_subset subset
    simpa only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero] using result

theorem replace_growth (state : CertificateRecord.State Nat) (target : Nat) (data : Data Nat)
    (bound : CertificateRecord.StoreBound state) :
    Growth (observe state) (observe (CertificateRecord.replaceData state target data).1) ∧
      Below (replace state target data) (observe (CertificateRecord.replaceData state target data).1) := by
  cases found : state.heap target with
  | none =>
    simp only [CertificateRecord.replaceData,found,replace]
    exact ⟨growth_refl (observe state) bound,below_append [observe state] [observe state] (observe state)
      (below_single (observe state) bound) (below_single (observe state) bound)⟩
  | some old =>
    have targetBound:=present_before state bound target (by simp [found])
    have finalBound:=some_write_bound state.heap state.next target ⟨old.parent,old.born,data⟩ bound targetBound
    have growth : Growth (observe state) (observe (CertificateRecord.replaceData state target data).1):=by
      refine ⟨by simp only [CertificateRecord.replaceData,found,observe];exact Nat.le_refl _,?_,?_⟩
      · simpa only [CertificateRecord.replaceData,found,observe] using finalBound
      · intro i hit
        simp only [CertificateRecord.replaceData,found,observe]
        exact some_write_support _ _ _ _ hit
    refine ⟨growth,?_⟩
    intro point member
    simp only [replace,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact ⟨bound,growth.limit,growth.support⟩
    · exact ⟨growth.bounded,Nat.le_refl _,subset_refl _⟩

end DynamicLexBFS.PaperCertificatePeakRecord
