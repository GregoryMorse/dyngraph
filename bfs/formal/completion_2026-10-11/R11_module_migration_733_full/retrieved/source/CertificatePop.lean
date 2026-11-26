module
public import CertificateRecord
public import IndexedFront

@[expose] public section


/-! Compose the actual partition pop with certificate recording. The
unchanged certificate handle is supplied by the live-cell map interface;
the theorem checks the whole retained representation and the exact pop
history. No new certificate or operation total is an input contract. -/
namespace DynamicLexBFS.CertificatePop
open History CertificateHeap CertificateContext
variable {α : Type} [DecidableEq α]

def record (state : CertificateRecord.State α) (target source : Nat) (v : α) (time : Nat)
    (empty : Bool) : CertificateRecord.State α × Nat :=
  if empty then
    let out := CertificateRecord.finishLeaf state target v time
    (out.1,out.2+1)
  else
    let out := CertificateRecord.fork state target (.pop v) time (.done v time) (.cell source)
    (out.1,out.2+1)

def popShape (target source next : Nat) (v : α) (time : Nat) (empty : Bool) : Shape α :=
  if empty then .done target v time else
    CertificateRecord.forkShape target next (.pop v) time (.done v time) (.cell source)

omit [DecidableEq α] in
theorem record_correct_cost (state : CertificateRecord.State α) (ctx : Context α)
    (target source : Nat) (v : α) (time : Nat) (empty : Bool)
    (hv : CertificateRecord.Valid state (plug ctx (.cell target source))) :
    CertificateRecord.Valid (record state target source v time empty).1
      (plug ctx (popShape target source state.next v time empty)) ∧
    (record state target source v time empty).2 ≤ 8 := by
  cases empty with
  | true =>
    have h := CertificateRecord.finish_leaf_correct_cost state ctx target source v time hv
    exact ⟨h.1,by simp [record,h.2]⟩
  | false =>
    have h := CertificateRecord.fork_correct_cost state ctx target source (.pop v) time
      (.done v time) (.cell source) hv
    exact ⟨h.1,by simp [record,h.2]⟩

theorem pop_absent (v : α) (time : Nat) (h : Tree α) (ha : v ∉ vertices h) :
    History.pop v time h = h := by
  induction h with
  | cell C =>
    change v ∉ C at ha
    simp only [History.pop,ite_eq_right ha]
  | done _ _ => rfl
  | branch _ _ _ l r ihl ihr =>
    have hl : v ∉ vertices l := fun hm => ha (List.mem_append.mpr (Or.inl hm))
    have hr : v ∉ vertices r := fun hm => ha (List.mem_append.mpr (Or.inr hm))
    simp only [History.pop,ihl hl,ihr hr]

theorem pop_fill (cells : Nat → List α) (ctx : Context α) (h : Tree α) (v : α) (time : Nat)
    (ha : v ∉ outsideVertices cells ctx) :
    History.pop v time (fill cells ctx h) = fill cells ctx (History.pop v time h) := by
  induction ctx with
  | hole => rfl
  | left _ _ _ inner right ih =>
    have hl : v ∉ outsideVertices cells inner := fun hm => ha (List.mem_append.mpr (Or.inl hm))
    have hr : v ∉ vertices (interpret cells right) := fun hm => ha (List.mem_append.mpr (Or.inr hm))
    simp only [fill,History.pop,ih hl,pop_absent v time _ hr]
  | right _ _ _ left inner ih =>
    have hl : v ∉ vertices (interpret cells left) := fun hm => ha (List.mem_append.mpr (Or.inl hm))
    have hr : v ∉ outsideVertices cells inner := fun hm => ha (List.mem_append.mpr (Or.inr hm))
    simp only [fill,History.pop,ih hr,pop_absent v time _ hl]

omit [DecidableEq α] in
theorem slot_outside (ctx : Context α) (target source : Nat)
    (hn : (slots (plug ctx (.cell target source))).Nodup) : source ∉ outsideSlots ctx := by
  have h := List.nodup_append.mp ((slots_plug ctx (.cell target source)).nodup hn)
  exact fun hm => h.2.2 source hm source (by simp [slots]) rfl

omit [DecidableEq α] in
theorem member_outside (cells : Nat → List α) (ctx : Context α) (target source : Nat) (v : α)
    (hn : (vertices (interpret cells (plug ctx (.cell target source)))).Nodup)
    (hv : v ∈ cells source) : v ∉ outsideVertices cells ctx := by
  rw [interpret_plug] at hn
  have h := List.nodup_append.mp ((vertices_fill cells ctx (.cell (cells source))).nodup hn)
  exact fun hm => h.2.2 v hm v hv rfl

theorem pop_payload (cells : Nat → List α) (target source next : Nat) (v : α) (vs : List α)
    (time : Nat) (hc : cells source = v :: vs) :
    interpret (IndexedOwners.eraseMembers cells source v)
      (popShape target source next v time vs.isEmpty) = History.pop v time (.cell (cells source)) := by
  cases vs <;> simp [popShape,CertificateRecord.forkShape,CertificateRecord.childShape,
    interpret,IndexedOwners.eraseMembers,History.pop,hc]

theorem pop_history (cells : Nat → List α) (ctx : Context α) (target source next : Nat)
    (v : α) (vs : List α) (time : Nat) (hc : cells source = v :: vs)
    (hs : (slots (plug ctx (.cell target source))).Nodup)
    (hv : (vertices (interpret cells (plug ctx (.cell target source)))).Nodup) :
    interpret (IndexedOwners.eraseMembers cells source v)
      (plug ctx (popShape target source next v time vs.isEmpty)) =
      History.pop v time (interpret cells (plug ctx (.cell target source))) := by
  have hout := slot_outside ctx target source hs
  have hframe : ∀ c ∈ outsideSlots ctx, IndexedOwners.eraseMembers cells source v c = cells c := by
    intro c hm
    have hn : c ≠ source := fun he => hout (he ▸ hm)
    simp [IndexedOwners.eraseMembers,hn]
  have hmember := member_outside cells ctx target source v hv (by simp [hc])
  rw [interpret_plug,pop_payload cells target source next v vs time hc,
    fill_frame cells _ ctx _ hframe,interpret_plug,pop_fill cells ctx _ v time hmember]
  rfl

omit [DecidableEq α] in
theorem pop_slots (ctx : Context α) (target source next : Nat) (v : α) (time : Nat)
    (empty : Bool) (hs : (slots (plug ctx (.cell target source))).Nodup) :
    (slots (plug ctx (popShape target source next v time empty))).Nodup := by
  have hout := slot_outside ctx target source hs
  apply slots_nodup_replace ctx (.cell target source) _ hs
  · cases empty <;> simp [popShape,CertificateRecord.forkShape,CertificateRecord.childShape,slots]
  · cases empty <;> simp [popShape,CertificateRecord.forkShape,CertificateRecord.childShape,slots,hout]

def pop (partition : IndexedRefinement.State α) (certificate : CertificateRecord.State α)
    (target source : Nat) (v : α) (time : Nat) :
    IndexedRefinement.State α × CertificateRecord.State α × Nat :=
  let removed := IndexedFront.pop partition
  let recorded := record certificate target source v time
    (IndexedCells.emptyCell removed.2.1.members source)
  (removed.2.1,recorded.1,removed.2.2+recorded.2+2)

/-- The output partition and stored certificate of this SAME combined
program represent the prescribed pop, including the no-event singleton
case. The selected charge includes the actual empty-cell test. -/
theorem pop_correct_cost (partition : IndexedRefinement.State α)
    (certificate : CertificateRecord.State α) (cells : Nat → List α) (ctx : Context α)
    (target source : Nat) (cs : List Nat) (v : α) (vs : List α) (time : Nat)
    (hp : IndexedRefinement.Valid partition cells (source :: cs))
    (hc : cells source = v :: vs)
    (hh : CertificateRecord.Valid certificate (plug ctx (.cell target source)))
    (hs : (slots (plug ctx (.cell target source))).Nodup)
    (hv : (vertices (interpret cells (plug ctx (.cell target source)))).Nodup) :
    let out := pop partition certificate target source v time
    let newCells := IndexedOwners.eraseMembers cells source v
    let newShape := plug ctx (popShape target source certificate.next v time vs.isEmpty)
    IndexedRefinement.Valid out.1 newCells (IndexedFront.afterOrder source cs vs) ∧
    CertificateRecord.Valid out.2.1 newShape ∧
    (slots newShape).Nodup ∧
    interpret newCells newShape = History.pop v time (interpret cells (plug ctx (.cell target source))) ∧
    out.2.2 ≤ 27 := by
  have hremoved := IndexedFront.pop_front_correct_cost partition cells source cs v vs hp hc
  have hflag := IndexedCells.empty_cell_iff (IndexedFront.pop partition).2.1.members
    (IndexedOwners.eraseMembers cells source v) hremoved.2.1.members source
  have hmembers : IndexedOwners.eraseMembers cells source v source = vs := by
    simp [IndexedOwners.eraseMembers,hc]
  rw [hmembers] at hflag
  have hempty : IndexedCells.emptyCell (IndexedFront.pop partition).2.1.members source = vs.isEmpty := by
    cases vs with
    | nil => exact hflag.mpr rfl
    | cons w ws =>
      apply Bool.eq_false_iff.mpr
      intro htrue
      have impossible := hflag.mp htrue
      contradiction
  have hrecord := record_correct_cost certificate ctx target source v time vs.isEmpty hh
  simp only [pop,hempty]
  refine ⟨hremoved.2.1,hrecord.1,pop_slots ctx target source certificate.next v time vs.isEmpty hs,
    pop_history cells ctx target source certificate.next v vs time hc hs hv,?_⟩
  have hcost := hremoved.2.2
  omega

end DynamicLexBFS.CertificatePop
