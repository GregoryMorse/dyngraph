module
public import CertificateMachine

@[expose] public section


/-! Ghost pending refinements describe the unprocessed original cells in
a grouped neighbor pass. A just-created hit/miss pair is not refined a
second time. The operational loop never evaluates this specification. -/
namespace DynamicLexBFS.CertificatePending
open History CertificateHeap CertificateContext
variable {α : Type}

def pending (cells : Nat → List α) (keys : List Nat) (pivot : α) (time : Nat) (A : α → Bool) :
    Shape α → Tree α
  | .cell _ c => if c ∈ keys then History.refine pivot time A (.cell (cells c)) else .cell (cells c)
  | .done _ v t => .done v t
  | .branch _ k t left right => .branch k t []
      (pending cells keys pivot time A left) (pending cells keys pivot time A right)

def fillPending (cells : Nat → List α) (keys : List Nat) (pivot : α) (time : Nat) (A : α → Bool) :
    Context α → Tree α → Tree α
  | .hole, h => h
  | .left _ k t inner right, h => .branch k t []
      (fillPending cells keys pivot time A inner h) (pending cells keys pivot time A right)
  | .right _ k t left inner, h => .branch k t []
      (pending cells keys pivot time A left) (fillPending cells keys pivot time A inner h)

theorem pending_nil (cells : Nat → List α) (pivot : α) (time : Nat) (A : α → Bool) (shape : Shape α) :
    pending cells [] pivot time A shape = interpret cells shape := by
  induction shape with
  | cell _ _ => simp [pending,interpret]
  | done _ _ _ => rfl
  | branch _ _ _ _ _ ihl ihr => simp only [pending,interpret,ihl,ihr]

theorem pending_congr (old new : Nat → List α) (oldKeys newKeys : List Nat)
    (pivot : α) (time : Nat) (A : α → Bool) (shape : Shape α)
    (hc : ∀ c ∈ slots shape, new c = old c)
    (hk : ∀ c ∈ slots shape, c ∈ newKeys ↔ c ∈ oldKeys) :
    pending new newKeys pivot time A shape = pending old oldKeys pivot time A shape := by
  induction shape with
  | cell i c => simp only [pending,hc c (by simp [slots]),hk c (by simp [slots])]
  | done _ _ _ => rfl
  | branch _ _ _ _ _ ihl ihr =>
    simp only [pending,ihl (fun c hm => hc c (by simp [slots,hm])) (fun c hm => hk c (by simp [slots,hm])),
      ihr (fun c hm => hc c (by simp [slots,hm])) (fun c hm => hk c (by simp [slots,hm]))]

theorem pending_unselected (cells : Nat → List α) (keys : List Nat) (pivot : α) (time : Nat)
    (A : α → Bool) (shape : Shape α) (ha : ∀ c ∈ slots shape, c ∉ keys) :
    pending cells keys pivot time A shape = interpret cells shape := by
  rw [← pending_nil cells pivot time A shape]
  apply pending_congr cells cells [] keys pivot time A shape (by intro _ _; rfl)
  intro c hc
  simp [ha c hc]

theorem pending_plug (cells : Nat → List α) (keys : List Nat) (pivot : α) (time : Nat)
    (A : α → Bool) (ctx : Context α) (shape : Shape α) :
    pending cells keys pivot time A (plug ctx shape) =
      fillPending cells keys pivot time A ctx (pending cells keys pivot time A shape) := by
  induction ctx with
  | hole => rfl
  | left _ _ _ _ _ ih => simp only [plug,pending,fillPending,ih]
  | right _ _ _ _ _ ih => simp only [plug,pending,fillPending,ih]

theorem fill_pending_equiv (cells : Nat → List α) (keys : List Nat) (pivot : α) (time : Nat)
    (A : α → Bool) (ctx : Context α) (old new : Tree α) (he : Equiv new old) :
    Equiv (fillPending cells keys pivot time A ctx new) (fillPending cells keys pivot time A ctx old) := by
  induction ctx with
  | hole => exact he
  | left _ _ _ _ _ ih => exact .branch ih (Equiv.refl _)
  | right _ _ _ _ _ ih => exact .branch (Equiv.refl _) ih

theorem fill_pending_congr (old new : Nat → List α) (oldKeys newKeys : List Nat)
    (pivot : α) (time : Nat) (A : α → Bool) (ctx : Context α) (tree : Tree α)
    (hc : ∀ c ∈ outsideSlots ctx, new c = old c)
    (hk : ∀ c ∈ outsideSlots ctx, c ∈ newKeys ↔ c ∈ oldKeys) :
    fillPending new newKeys pivot time A ctx tree = fillPending old oldKeys pivot time A ctx tree := by
  induction ctx with
  | hole => rfl
  | left _ _ _ _ right ih =>
    simp only [fillPending,
      ih (fun c hm => hc c (by simp [outsideSlots,hm])) (fun c hm => hk c (by simp [outsideSlots,hm])),
      pending_congr old new oldKeys newKeys pivot time A right
        (fun c hm => hc c (by simp [outsideSlots,hm])) (fun c hm => hk c (by simp [outsideSlots,hm]))]
  | right _ _ _ left _ ih =>
    simp only [fillPending,
      ih (fun c hm => hc c (by simp [outsideSlots,hm])) (fun c hm => hk c (by simp [outsideSlots,hm])),
      pending_congr old new oldKeys newKeys pivot time A left
        (fun c hm => hc c (by simp [outsideSlots,hm])) (fun c hm => hk c (by simp [outsideSlots,hm]))]

/-- Process the head original cell, leaving exactly the tail cells pending.
Neither fresh child is processed again in this pivot's remaining pass. -/
theorem one_hit [DecidableEq α] (cells : Nat → List α) (ctx : Context α)
    (target source fresh next : Nat) (pivot : α) (time : Nat) (hits : List α) (A : α → Bool)
    (keys : List Nat) (hs : (slots (plug ctx (.cell target source))).Nodup)
    (hf : fresh ∉ slots (plug ctx (.cell target source))) (hsk : source ∉ keys) (hfk : fresh ∉ keys)
    (he : cells fresh = []) (hn : (cells source).Nodup) (hh : hits.Nodup) (hne : hits ≠ [])
    (hm : ∀ v, v ∈ hits ↔ v ∈ cells source ∧ A v = true) :
    Equiv (pending (IndexedCells.batchMembers cells source fresh hits) keys pivot time A
      (plug ctx (CertificateRecord.forkShape target next (.hit pivot) time (.cell fresh) (.cell source))))
      (pending cells (source :: keys) pivot time A (plug ctx (.cell target source))) := by
  have hsource := CertificatePop.slot_outside ctx target source hs
  have hfresh : fresh ∉ outsideSlots ctx :=
    fun hc => hf ((mem_slots_plug ctx _ fresh).mpr (Or.inl hc))
  have hfs : fresh ≠ source := by
    intro h
    exact hf ((mem_slots_plug ctx _ fresh).mpr (Or.inr (by simp [slots,h])))
  have hframe : ∀ c ∈ outsideSlots ctx, IndexedCells.batchMembers cells source fresh hits c = cells c := by
    intro c hc
    have hcs : c ≠ source := fun h => hsource (h ▸ hc)
    have hcf : c ≠ fresh := fun h => hfresh (h ▸ hc)
    simp [IndexedCells.batchMembers,hcs,hcf]
  have hkeys : ∀ c ∈ outsideSlots ctx, c ∈ keys ↔ c ∈ source :: keys := by
    intro c hc
    have hcs : c ≠ source := fun h => hsource (h ▸ hc)
    simp [hcs]
  have hnew := pending_unselected (IndexedCells.batchMembers cells source fresh hits) keys pivot time A
    (CertificateRecord.forkShape target next (.hit pivot) time (.cell fresh) (.cell source))
    (by simpa [CertificateRecord.forkShape,CertificateRecord.childShape,slots] using And.intro hfk hsk)
  rw [pending_plug,pending_plug,hnew,
    fill_pending_congr cells _ (source :: keys) keys pivot time A ctx _ hframe hkeys]
  simp only [pending,List.mem_cons_self,ite_true]
  exact fill_pending_equiv cells (source :: keys) pivot time A ctx _ _
    (CertificateHit.hit_payload cells target source fresh next pivot time hits A hfs he hn hh hne hm)

theorem computed_pending (owner : α → Option Nat) (cells : Nat → List α) (neighbors : List α)
    (pivot : α) (time : Nat) (A : α → Bool) (shape : Shape α)
    (hr : IndexedOwners.Rep owner cells) (ha : ∀ v, v ∈ neighbors ↔ A v = true) :
    pending cells ((NeighborGroups.groups owner neighbors).map Prod.fst) pivot time A shape =
      History.refine pivot time A (interpret cells shape) := by
  induction shape with
  | cell i c =>
    by_cases hc : c ∈ (NeighborGroups.groups owner neighbors).map Prod.fst
    · simp [pending,interpret,hc]
    · have hfalse : ∀ v ∈ cells c, A v = false := by
        intro v hv
        apply Bool.eq_false_iff.mpr
        intro hA
        have hm := (NeighborGroups.members_exact owner cells neighbors A hr ha c v).mpr ⟨hv,hA⟩
        obtain ⟨z,hz,_⟩ := List.mem_map.mp hm
        have hzf := List.mem_filter.mp hz
        have hzc : z.2 = c := by simpa using hzf.2
        exact hc ((FringeGrouping.groups_key_membership (NeighborGroups.labels owner neighbors) c).mpr
          (List.mem_map.mpr ⟨z,hzf.1,hzc⟩))
      have he : (cells c).filter A = [] := List.filter_eq_nil_iff.mpr
        (fun v hv => Bool.eq_false_iff.mp (hfalse v hv))
      simp [pending,interpret,hc,History.refine,MemberLists.record,he,embed]
  | done _ _ _ => rfl
  | branch _ _ _ _ _ ihl ihr => simp only [pending,interpret,History.refine,ihl,ihr]

end DynamicLexBFS.CertificatePending
