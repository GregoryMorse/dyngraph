module
public import PaperWholeSpaceGroupingPeak
public import PaperLeafFringeMean

@[expose] public section

set_option maxHeartbeats 1000000

/-! LEX:lem:fringe, S04.space. The actual reconstruction restores its
certificate dictionary lookups after clearing its memo and temporary
group heads. This is the frame needed by the following owned drain. -/
namespace DynamicLexBFS.PaperWholeSpaceFringeReset
open History CertificateHeap PaperHashBuckets PaperWordKeys PaperLinearCursor
open PaperRequestProgram PaperRequestBind PaperWholeSpaceGroupingTrace

theorem fringe_restores {width : Nat} (bits T : Nat) (input : List (Nat × Nat))
    (state : CertificateMachine.State Nat) (hs : StoredExecutable.Supported state)
    (records : List Entry) (c : Cursor) (hm : PaperMachineWord.Rep bits records state)
    (hc : PaperCertificateWord.Closed bits state.certificate.heap)
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none)) (heads : NoHeads bits records)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hT : T<2^bits)
    (hx : ∀ z ∈ input,z.1<2^bits ∧ z.2<2^bits) (length : input.length<2^bits) :
    ∀ q,lookup (meaning (PaperFringeMean.program width bits T input) c records).records q=lookup records q := by
  let F := StoredExecutable.forest state T hs
  let walked := MemoWalk.batch F (input.map Prod.snd) (fun _ => none)
  let a := meaning (PaperFringeMean.batch width bits T (input.map Prod.snd)) c records
  have ha := PaperFringeMean.batch_meaning bits T (input.map Prod.snd) state hs records c (fun _ => none)
    hm.certificate hc hmem (by intro x y hx he;cases he) (by intro x y he;cases he) hw size hT
    (by
      intro x member
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp member
      exact (hx z hz).2)
  have fresh : ∀ x ∈ walked.fresh,x<2^bits := by
    intro x member
    apply ha.fresh x
    rw [ha.answer]
    exact member
  let b := meaning (PaperPositionWordProgram.clears width bits walked.fresh) a.cursor a.records
  have hb := PaperFringeMean.clear_frame (width:=width) bits walked.fresh a.records a.cursor (by omega) fresh
  have off : PaperFringeMean.Frame bits records b.records :=
    PaperIndexedWordFrame.keeps_trans _ records a.records b.records ha.frame hb
  have noHeads : NoHeads bits b.records := by
    intro x hx
    rw [off _ (by
      intro k hk
      exact pack_tag_ne bits 8 0 x 3 0 k (Nat.two_pow_pos bits) hx (Nat.two_pow_pos bits) hk (by decide))]
    exact heads x hx
  let pairs := List.zip (input.map Prod.fst) walked.answers
  have bounds : ∀ z ∈ pairs,z.2<2^bits ∧ z.1<2^bits := by
    intro z hz
    have members := List.of_mem_zip hz
    refine ⟨?_,?_⟩
    · apply ha.bounded z.2
      rw [ha.answer]
      exact members.2
    · obtain ⟨p,hp,he⟩ := List.mem_map.mp members.1
      rw [←he]
      exact (hx p hp).1
  have pairLength : pairs.length≤input.length := by
    simp only [pairs,List.length_zip,List.length_map]
    exact Nat.min_le_left _ _
  have restored := group_restores (width:=width) bits pairs b.records b.cursor hw bounds (by omega) noHeads
  have lookup_return (q : Nat) :
      lookup (meaning (PaperFringeMean.program width bits T input) c records).records q=lookup b.records q := by
    have starts := PaperFringeReconstruct.second_refines input
    have vertices := PaperFringeReconstruct.first_refines input
    have pair := PaperFringeReconstruct.pair_refines (input.map Prod.fst) walked.answers
    simp only [PaperFringeMean.program,starts.1,vertices.1,meaning_charge,meaning_bind]
    rw [ha.answer,pair.1]
    exact restored q
  intro q
  by_cases unchanged : PaperFringeMean.Protected bits q
  · exact (lookup_return q).trans (off q unchanged)
  · have temporary : ∃ k,k<2^bits ∧ q=pack bits 3 0 k := by
      apply Classical.byContradiction
      intro absent
      apply unchanged
      intro k hk same
      exact absent ⟨k,hk,same⟩
    obtain ⟨k,hk,rfl⟩ := temporary
    have cleared := (PaperFringeMean.correct (width:=width) bits T input state hs records c hm hc hmem
      hw size hT hx length).reset k hk
    exact cleared.trans (hmem k hk).symm

end DynamicLexBFS.PaperWholeSpaceFringeReset
