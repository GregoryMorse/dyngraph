module
public import PaperRegistrationProgram

@[expose] public section

/-! All registered entry cases execute their actual guard and the same
cached active client. Ghost order/universe witnesses select no code arm. -/
namespace DynamicLexBFS.PaperEntryProgram
open PaperVerifierMeter Completion IndexedCost PaperGraphSupport
variable {α : Type} [DecidableEq α]

def active (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (succ pred : α → List α) : Result (List α × PaperStoredRegistration.State α × List α) :=
  let core := state.base.base.base.core
  let T := (core.globalOrder.position x).getD 0
  let up := PaperActiveCache.ascend core.machine.base.certificate.heap T (core.registered+3) state.tip
  let changed := PaperActiveGraph.update state.base (PaperLexCore.model_supported E r V order state.base hm.1)
    ins x y r succ pred
  let walked := PaperActiveCache.descend changed.value.2.1.base.base.core.machine.base.certificate.heap (core.registered+3) up.value
  let normalized := PaperActiveCache.normalize changed.value.2.1.base.base.core.machine walked.value
  ⟨(changed.value.1,⟨PaperCachedInitialize.install changed.value.2.1 normalized.value.1,normalized.value.2⟩,changed.value.2.2),
    up.words+changed.words+walked.words+normalized.words+128,
    up.requests+changed.requests+walked.requests+normalized.requests+1⟩

set_option maxHeartbeats 1000000 in
theorem active_eq (ins : Bool) (E : α → α → Bool) (r x y : α) (V order pre post : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (hseg : PaperStoredRegistration.Model E r V (pre++x::post) state) (succ pred : α → List α) :
    active ins E r x y V order state hm succ pred = PaperActiveCache.update ins E r x y V pre post state hseg succ pred := by
  unfold active PaperActiveCache.update
  with_reducible rfl

def dispatch (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (succ pred : α → List α) : Result (PaperStoredRegistration.State α) :=
  let guard := PaperFrontend.probe ins (E x y) state.base.base.base.core.globalOrder.position x y
  if guard.idle then ⟨state,guard.words+256,2+guard.positionReads⟩ else
    let out := active ins E r x y V order state hm succ pred
    ⟨out.value.2.1,out.words+guard.words+256,out.requests+2+guard.positionReads⟩

theorem dispatch_refines (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (succ pred : α → List α) :
    (dispatch ins E r x y V order state hm succ pred).value=
      PaperCachedFrontend.stateAfter state (PaperCachedFrontend.dispatch ins E r x y V order state hm succ pred) := by
  by_cases hi : (PaperFrontend.probe ins (E x y) state.base.base.base.core.globalOrder.position x y).idle=true
  · simp only [dispatch,ite_eq_left hi,PaperCachedFrontend.dispatch,PaperCachedFrontend.stateAfter]
  · have hf : (PaperFrontend.probe ins (E x y) state.base.base.base.core.globalOrder.position x y).idle=false := by
      cases he : (PaperFrontend.probe ins (E x y) state.base.base.base.core.globalOrder.position x y).idle with
      | false => rfl
      | true => exact False.elim (hi he)
    obtain ⟨pre,post,he,_,_⟩ := PaperFrontend.active_segment ins E x y _ order hm.1.core.core.core.core.globalOrder hf
    have hseg : PaperStoredRegistration.Model E r V (pre++x::post) state := by rw [← he]; exact hm
    have hr := PaperActiveCache.update_refines ins E r x y V pre post state hseg succ pred
    simp only [dispatch,ite_eq_right hi,active_eq ins E r x y V order pre post state hm hseg succ pred,
      hr.1,PaperCachedFrontend.dispatch,PaperCachedFrontend.stateAfter,
      PaperCachedFrontend.active_eq ins E r x y V order pre post state hm hseg succ pred]

omit [DecidableEq α] in
theorem take_prefix (pre : List α) (x : α) (post : List α) :
    (pre++x::post).take (pre.length+1)=pre++[x] := by
  induction pre with
  | nil => rfl
  | cons a pre ih => simpa only [List.cons_append,List.length_cons,List.take_succ_cons] using congrArg (List.cons a) ih

def budget (ins : Bool) (E : α → α → Bool) (x y : α) (V order : List α)
    (position : PositionStore.Store α) (succ pred : α → List α) : Nat :=
  if (PaperFrontend.probe ins (E x y) position x y).idle then 1 else
    let U := remaining V (order.take ((position x).getD 0))
    1+U.length+mass (fun v => (succ v).length) U+mass (fun v => (pred v).length) U

theorem idle_bound (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (succ pred : α → List α)
    (hi : (PaperFrontend.probe ins (E x y) state.base.base.base.core.globalOrder.position x y).idle=true) :
    units (dispatch ins E r x y V order state hm succ pred) ≤ 512 := by
  have h := PaperFrontend.probe_metrics ins (E x y) state.base.base.base.core.globalOrder.position x y
  simp only [dispatch,ite_eq_left hi,units]; omega

theorem correct_client_bound (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (succ pred : α → List α) (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V)
    (hins : ins=true → x ∈ V ∧ y ∈ V)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E x y v w=true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E x y p v=true) :
    (∃ selected, PaperStoredRegistration.Model (Dynamic.update ins E x y) r V selected
      (dispatch ins E r x y V order state hm succ pred).value) ∧
    units (dispatch ins E r x y V order state hm succ pred) ≤
      144115188075855872*budget ins E x y V order state.base.base.base.core.globalOrder.position succ pred := by
  have he := dispatch_refines ins E r x y V order state hm succ pred
  have hc := PaperCachedFrontend.dispatch_preserves ins E r x y V order state hm succ pred hr hn hs hins hsucc hsn hpred
  refine ⟨by rw [he]; exact hc,?_⟩
  by_cases hi : (PaperFrontend.probe ins (E x y) state.base.base.base.core.globalOrder.position x y).idle=true
  · have hb := idle_bound ins E r x y V order state hm succ pred hi
    simp only [budget,ite_eq_left hi]; omega
  · have hf : (PaperFrontend.probe ins (E x y) state.base.base.base.core.globalOrder.position x y).idle=false := by
      cases h : (PaperFrontend.probe ins (E x y) state.base.base.base.core.globalOrder.position x y).idle with
      | false => rfl
      | true => exact False.elim (hi h)
    have hg := hm.1.core.core.core.core.globalOrder
    obtain ⟨pre,post,horder,ha,hkeep⟩ := PaperFrontend.active_segment ins E x y _ order hg hf
    have hseg : PaperStoredRegistration.Model E r V (pre++x::post) state := by rw [← horder]; exact hm
    have hxy := changed_endpoints ins E x y V hs hins ha
    have hb := PaperActiveCache.correct_client_bound ins E r x y V pre post state hseg succ pred
      hr hn hxy.2 hkeep ha hsucc hsn hpred (support_closed E V hs)
      (support_closed _ V (support_after ins E x y V V hs (fun _ h => h) hins))
    have hp := GlobalOrder.pivot_position state.base.base.base.core.globalOrder pre post x
      (by rw [← horder]; exact hg)
    have hu : order.take ((state.base.base.base.core.globalOrder.position x).getD 0)=pre++[x] := by
      rw [hp,horder]; exact take_prefix pre x post
    have hguard := PaperFrontend.probe_metrics ins (E x y) state.base.base.base.core.globalOrder.position x y
    dsimp only at hb
    simp only [dispatch,ite_eq_right hi,active_eq ins E r x y V order pre post state hm hseg succ pred,units]
    simp only [units] at hb
    simp only [budget,ite_eq_right hi,hu]
    omega

end DynamicLexBFS.PaperEntryProgram
