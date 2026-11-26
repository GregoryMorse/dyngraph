module
public import PaperWholeSpaceClearPeak
public import PaperCutCollectMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

/-! LEX:extra:reclamation and LEX:complexity:certificate_space. A collapse
retains one saved header while releasing the old subtree before writing the
replacement. Cut-root collection adds at most eight records per finished
group. The bounds include both dictionary banks and the current migration. -/
namespace DynamicLexBFS.PaperWholeSpaceCorrectionPoints
open CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperLeafFringeMean

theorem collapse_peak {width : Nat} (bits fuel target slot : Nat) (state : CertificateReclaim.Stores Nat)
    (records live : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records live cc dc (old seed))
    (rep : PaperReclaimMeanBase.Rep bits records live state) (closed : PaperCertificateWord.Closed bits state.heap)
    (hw : 2*bits+3≤width) (size : 7<2^bits) (valid : target<2^bits) (available : slot<2^bits)
    (room : records.length+16<2^(width-2)) (doneRoom : live.length+16<2^(width-2)) :
    ∀ seed, Within (128*(records.length+live.length+16)) (collapse bits fuel target slot seed (old seed)) := by
  let next := fun seed => (PaperReclaimMeanBase.read bits target seed (old seed)).value.2
  obtain ⟨nc,found,_⟩ := PaperReclaimMeanBase.read_mean bits target state records live cc dc old hold rep hw size valid room
  have nextModel (seed) : Models seed records live nc dc (next seed) := (found seed).1
  intro seed
  unfold collapse
  dsimp only
  rw [(found seed).2]
  apply within_append (read_peak bits target state.heap records live cc dc seed (old seed) (hold seed) rep.heap
    hw size valid room doneRoom)
  cases reply : state.heap target with
  | none =>
    intro point seen
    change point ∈ [resident (next seed)] at seen
    rw [List.mem_singleton.mp seen]
    have words := resident_peak seed (next seed) records live nc dc (nextModel seed) (by omega) (by omega) (by omega)
    omega
  | some node =>
    let cleared := fun hash => (PaperReclaimMean.clear bits fuel target hash (next hash)).value
    obtain ⟨nr,nd,rc,rdc,returned,stable,_⟩ := PaperReclaimMean.clear_mean bits fuel target state records live nc dc
      next nextModel rep closed hw size valid room doneRoom
    let substrate := (CertificateReclaim.clear fuel target state).1
    have bounds := closed target node valid reply
    have fit := (PaperCollapseMean.install_correct (width:=width) bits target slot node substrate nr nd rc
      stable.represented stable.heap_closed hw size valid available bounds.2.1 bounds.2.2.1).2.2
    have retained : nr.length≤records.length := stable.certificate_length
    have stillDone : nd.length≤live.length := stable.done_length
    have first := clear_peak bits fuel target state records live nc dc next nextModel rep closed hw size valid room doneRoom seed
    change Within _ (clear bits fuel target seed (next seed) ++
      certificate seed (PaperCollapseMean.installProgram width bits target slot node) (cleared seed))
    apply within_append first
    intro point seen
    have words := certificate_peak seed (cleared seed) _ nr nd rc rdc (returned seed) (by omega)
      8 (Nat.le_of_eq fit) (by omega) (by omega) point seen
    omega

theorem collect_peak {width : Nat} (bits : Nat) (groups : List (Nat × List Nat)) (state : CollapseView.State Nat)
    (records live : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records live cc dc (old seed))
    (rep : PaperReclaimMeanBase.Rep bits records live state.stores)
    (closed : PaperCertificateWord.Closed bits state.stores.heap) (hw : 2*bits+4≤width) (size : 7<2^bits)
    (keys : ∀ row ∈ groups,row.1<2^bits) (slots : state.nextSlot+groups.length<2^bits)
    (room : records.length+8*groups.length+16<2^(width-2)) (doneRoom : live.length+16<2^(width-2)) :
    ∀ seed, Within (128*(records.length+live.length+8*groups.length+16))
      (collect bits state.nextNode groups state.nextSlot seed (old seed)) := by
  induction groups generalizing state records live cc dc old with
  | nil =>
    intro seed point seen
    change point ∈ [resident (old seed)] at seen
    rw [List.mem_singleton.mp seen]
    have words := resident_peak seed (old seed) records live cc dc (hold seed) (by omega) (by omega) (by omega)
    simp only [List.length_nil]
    omega
  | cons head tail ih =>
    obtain ⟨target,vertices⟩ := head
    have key := keys (target,vertices) List.mem_cons_self
    have slot : state.nextSlot<2^bits := by omega
    let next := (CollapseView.collapse state target).1
    let afterFirst := fun seed => (PaperCollapseMean.collapse bits state.nextNode target state.nextSlot seed (old seed)).value
    obtain ⟨nr,nd,rc,rdc,returned,post,_⟩ := PaperCollapseMean.collapse_mean bits state.nextNode target state.nextSlot
      state.stores records live cc dc old hold rep closed (by omega) size key slot (by omega) doneRoom
    have grew : nr.length≤records.length+8 := post.certificate_length
    have shrank : nd.length≤live.length := post.done_length
    simp only [List.length_cons] at slots room ⊢
    have nextSlot : next.nextSlot+tail.length<2^bits := by
      change state.nextSlot+1+tail.length<2^bits
      omega
    intro seed
    change Within _ (collapse bits state.nextNode target state.nextSlot seed (old seed) ++
      collect bits next.nextNode tail next.nextSlot seed (afterFirst seed))
    have first := collapse_peak bits state.nextNode target state.nextSlot state.stores records live cc dc old hold
      rep closed (by omega) size key slot (by omega) doneRoom seed
    have rest := ih next nr nd rc rdc afterFirst returned post.represented post.heap_closed
      (fun row member => keys row (List.mem_cons_of_mem _ member)) nextSlot (by omega) (by omega) seed
    exact within_append (within_mono first (by omega)) (within_mono rest (by omega))

end DynamicLexBFS.PaperWholeSpaceCorrectionPoints
