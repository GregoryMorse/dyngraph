module
public import CertificatePop

@[expose] public section


/-! Join maintained member/outer-list splitting to a stored hit event.
The recorded event includes its empty miss, including hit-all and
singleton hits. Membership permutations are exactly History.Equiv. -/
namespace DynamicLexBFS.CertificateHit
open History CertificateHeap CertificateContext
variable {α : Type} [DecidableEq α]

theorem remove_exact (C hits : List α) (A : α → Bool) (hn : C.Nodup)
    (hm : ∀ v, v ∈ hits ↔ v ∈ C ∧ A v = true) :
    IndexedSplit.removeHits C hits = C.filter (fun v => !A v) := by
  rw [IndexedSplit.remove_hits_filter C hits hn]
  apply List.filter_congr
  intro v hv
  have he : hits.contains v = A v := by
    cases hA : A v with
    | false =>
      apply Bool.eq_false_iff.mpr
      intro hh
      exact Bool.noConfusion (hA.symm.trans ((hm v).mp (List.contains_iff_mem.mp hh)).2)
    | true => exact List.contains_iff_mem.mpr ((hm v).mpr ⟨hv,hA⟩)
  rw [he]

theorem hit_payload (cells : Nat → List α) (target source fresh next : Nat)
    (pivot : α) (time : Nat) (hits : List α) (A : α → Bool)
    (hsf : fresh ≠ source) (he : cells fresh = []) (hn : (cells source).Nodup)
    (hh : hits.Nodup) (hne : hits ≠ [])
    (hm : ∀ v, v ∈ hits ↔ v ∈ cells source ∧ A v = true) :
    Equiv (interpret (IndexedCells.batchMembers cells source fresh hits)
      (CertificateRecord.forkShape target next (.hit pivot) time (.cell fresh) (.cell source)))
      (History.refine pivot time A (.cell (cells source))) := by
  have hperm : hits.Perm ((cells source).filter A) := by
    apply (List.perm_ext_iff_of_nodup hh (hn.filter A)).mpr
    intro v
    simpa only [List.mem_filter] using hm v
  have hf : (cells source).filter A ≠ [] := fun hz => hne (hperm.trans (by rw [hz])).eq_nil
  have hmiss := remove_exact (cells source) hits A hn hm
  simp only [CertificateRecord.forkShape,CertificateRecord.childShape,interpret,
    History.refine,MemberLists.record,ite_eq_right hf,embed]
  refine .branch (.cell ?_) (.cell ?_)
  · simpa [IndexedCells.batchMembers,hsf,he] using hperm
  · simp only [IndexedCells.batchMembers,hmiss]
    exact List.Perm.refl _

omit [DecidableEq α] in
theorem hit_slots (ctx : Context α) (target source fresh next : Nat) (pivot : α) (time : Nat)
    (hs : (slots (plug ctx (.cell target source))).Nodup)
    (hf : fresh ∉ slots (plug ctx (.cell target source))) :
    (slots (plug ctx (CertificateRecord.forkShape target next (.hit pivot) time
      (.cell fresh) (.cell source)))).Nodup := by
  have hsource := CertificatePop.slot_outside ctx target source hs
  have hfresh : fresh ∉ outsideSlots ctx :=
    fun hm => hf ((mem_slots_plug ctx _ fresh).mpr (Or.inl hm))
  have hneq : fresh ≠ source := by
    intro he
    exact hf ((mem_slots_plug ctx _ fresh).mpr (Or.inr (by simp [slots,he])))
  apply slots_nodup_replace ctx (.cell target source) _ hs
  · simpa [CertificateRecord.forkShape,CertificateRecord.childShape,slots] using hneq
  · simpa [CertificateRecord.forkShape,CertificateRecord.childShape,slots] using
      And.intro hfresh hsource

theorem hit_history (cells : Nat → List α) (ctx : Context α)
    (target source fresh next : Nat) (pivot : α) (time : Nat) (hits : List α) (A : α → Bool)
    (hs : (slots (plug ctx (.cell target source))).Nodup)
    (hf : fresh ∉ slots (plug ctx (.cell target source)))
    (he : cells fresh = []) (hn : (cells source).Nodup) (hh : hits.Nodup) (hne : hits ≠ [])
    (hm : ∀ v, v ∈ hits ↔ v ∈ cells source ∧ A v = true) :
    Equiv (interpret (IndexedCells.batchMembers cells source fresh hits)
      (plug ctx (CertificateRecord.forkShape target next (.hit pivot) time (.cell fresh) (.cell source))))
      (fill cells ctx (History.refine pivot time A (.cell (cells source)))) := by
  have hsource := CertificatePop.slot_outside ctx target source hs
  have hfresh : fresh ∉ outsideSlots ctx :=
    fun hm => hf ((mem_slots_plug ctx _ fresh).mpr (Or.inl hm))
  have hneq : fresh ≠ source := by
    intro heq
    exact hf ((mem_slots_plug ctx _ fresh).mpr (Or.inr (by simp [slots,heq])))
  have hframe : ∀ c ∈ outsideSlots ctx, IndexedCells.batchMembers cells source fresh hits c = cells c := by
    intro c hc
    have hcs : c ≠ source := fun heq => hsource (heq ▸ hc)
    have hcf : c ≠ fresh := fun heq => hfresh (heq ▸ hc)
    simp [IndexedCells.batchMembers,hcs,hcf]
  rw [interpret_plug,fill_frame cells _ ctx _ hframe]
  exact fill_equiv cells ctx _ _ (hit_payload cells target source fresh next pivot time hits A
    hneq he hn hh hne hm)

def split (partition : IndexedRefinement.State α) (certificate : CertificateRecord.State α)
    (target source fresh : Nat) (hits : List α) (pivot : α) (time : Nat) :
    IndexedRefinement.State α × CertificateRecord.State α × Nat :=
  let moved := IndexedRefinement.split partition source fresh hits
  let recorded := CertificateRecord.fork certificate target (.hit pivot) time (.cell fresh) (.cell source)
  (moved.1,recorded.1,moved.2+recorded.2)

/-- The combined split actually edits both indexed partition and stored
certificate. The local hit enumeration is later supplied by the checked
adjacency grouping program; the theorem assumes no resulting state. -/
theorem split_correct_cost (partition : IndexedRefinement.State α)
    (certificate : CertificateRecord.State α) (cells : Nat → List α) (ctx : Context α)
    (target source fresh : Nat) (pre post : List Nat) (hits : List α) (pivot : α) (time : Nat)
    (A : α → Bool) (hp : IndexedRefinement.Valid partition cells (pre ++ source :: post))
    (hf : fresh ∉ 0 :: (pre ++ source :: post))
    (hc : CertificateRecord.Valid certificate (plug ctx (.cell target source)))
    (hs : (slots (plug ctx (.cell target source))).Nodup)
    (hfs : fresh ∉ slots (plug ctx (.cell target source)))
    (hh : hits.Nodup) (hne : hits ≠ [])
    (hm : ∀ v, v ∈ hits ↔ v ∈ cells source ∧ A v = true) :
    let out := split partition certificate target source fresh hits pivot time
    let newCells := IndexedCells.batchMembers cells source fresh hits
    let newShape := plug ctx (CertificateRecord.forkShape target certificate.next (.hit pivot) time
      (.cell fresh) (.cell source))
    IndexedRefinement.Valid out.1 newCells
      (IndexedRefinement.orderSpec pre post source fresh (IndexedSplit.removeHits (cells source) hits)) ∧
    CertificateRecord.Valid out.2.1 newShape ∧
    (slots newShape).Nodup ∧
    Equiv (interpret newCells newShape) (fill cells ctx (History.refine pivot time A (.cell (cells source)))) ∧
    out.2.2 ≤ 12 * hits.length + 19 := by
  have hpart := IndexedRefinement.split_correct_cost partition cells pre post source fresh hits hp hf
    hh (fun v hv => ((hm v).mp hv).1) hne
  have hcert := CertificateRecord.fork_correct_cost certificate ctx target source (.hit pivot) time
    (.cell fresh) (.cell source) hc
  have hempty : cells fresh = [] := by
    by_cases he : cells fresh = []
    · exact he
    · exact False.elim (hf (List.mem_cons_of_mem 0 ((hp.live fresh).mp he)))
  have hn := IndexedCells.cells_nodup partition.members cells hp.members source
  refine ⟨hpart.1,hcert.1,hit_slots ctx target source fresh certificate.next pivot time hs hfs,
    hit_history cells ctx target source fresh certificate.next pivot time hits A hs hfs hempty hn hh hne hm,?_⟩
  change (IndexedRefinement.split partition source fresh hits).2 +
    (CertificateRecord.fork certificate target (.hit pivot) time (.cell fresh) (.cell source)).2 ≤ _
  rw [hcert.2]
  have hcost := hpart.2
  omega

end DynamicLexBFS.CertificateHit
