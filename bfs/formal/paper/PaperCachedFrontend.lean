module
public import PaperEndpointRegistration

@[expose] public section

/-! S02.correct/S02.termination / LEX:thm:correct and mixed_sequences.
All-case dispatch retains the actual cache on inert updates and invokes
the SAME checked cache repair on active updates. Ghost order witnesses
affect no program result; fresh endpoint preparation is composed separately. -/
namespace DynamicLexBFS.PaperCachedFrontend
open History Completion PaperGraphSupport PaperCacheWalk PaperCacheAscent PaperCachedInitialize
variable {α : Type} [DecidableEq α]

def active (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (succ pred : α → List α) : PaperCachedRepair.Result α :=
  let core := state.base.base.base.core
  let T := (core.globalOrder.position x).getD 0
  let up := ascend core.machine.base.certificate.heap T (core.registered+3) state.tip
  let changed := CircularRawUpdate.update state.base (PaperLexCore.model_supported E r V order state.base hm.1) ins x y r succ pred
  let walked := descend changed.state.base.base.core.machine.base.certificate.heap (core.registered+3) up.node
  let normalized := PaperCacheNormalize.normalize changed.state.base.base.core.machine walked.node
  ⟨changed.suffix,changed.deleted,⟨install changed.state normalized.state,normalized.tip⟩,
    up.reads,walked.reads,changed.charge+up.charge+walked.charge+normalized.charge+64⟩

theorem active_eq (ins : Bool) (E : α → α → Bool) (r x y : α) (V order pre post : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (hseg : PaperStoredRegistration.Model E r V (pre ++ x :: post) state) (succ pred : α → List α) :
    active ins E r x y V order state hm succ pred = PaperCachedRepair.update ins E r x y V pre post state hseg succ pred := rfl

def dispatch (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (succ pred : α → List α) : Option (PaperCachedRepair.Result α) :=
  if (PaperFrontend.probe ins (E x y) state.base.base.base.core.globalOrder.position x y).idle = true then none
  else some (active ins E r x y V order state hm succ pred)

def stateAfter (old : PaperStoredRegistration.State α) : Option (PaperCachedRepair.Result α) → PaperStoredRegistration.State α
  | none => old
  | some changed => changed.state

theorem dispatch_independent_order (ins : Bool) (E : α → α → Bool) (r x y : α)
    (V left right : List α) (state : PaperStoredRegistration.State α)
    (hl : PaperStoredRegistration.Model E r V left state) (hr : PaperStoredRegistration.Model E r V right state)
    (succ pred : α → List α) :
    dispatch ins E r x y V left state hl succ pred = dispatch ins E r x y V right state hr succ pred := rfl

theorem dispatch_preserves (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (succ pred : α → List α) (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V)
    (hins : ins = true → x ∈ V ∧ y ∈ V)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E x y v w = true)
    (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E x y p v = true) :
    ∃ selected, PaperStoredRegistration.Model (Dynamic.update ins E x y) r V selected
      (stateAfter state (dispatch ins E r x y V order state hm succ pred)) := by
  have hg := hm.1.core.core.core.core.globalOrder
  have hc := support_closed E V hs
  have hsnew := support_after ins E x y V V hs (fun _ h => h) hins
  have hcnew := support_closed _ V hsnew
  by_cases hi : (PaperFrontend.probe ins (E x y) state.base.base.base.core.globalOrder.position x y).idle = true
  · have hmnew := PaperInertState.model_transport E _ r V order state.base hm.1 hr hn
      (PaperFrontend.idle_ahead ins E x y _ order hg hi)
    simpa only [dispatch,ite_eq_left hi,stateAfter] using Exists.intro order (And.intro hmnew.1 hm.2)
  · have hf : (PaperFrontend.probe ins (E x y) state.base.base.base.core.globalOrder.position x y).idle = false := by
      cases h : (PaperFrontend.probe ins (E x y) state.base.base.base.core.globalOrder.position x y).idle with
      | false => rfl
      | true => exact False.elim (hi h)
    obtain ⟨pre,post,he,ha,hkeep⟩ := PaperFrontend.active_segment ins E x y _ order hg hf
    have hseg : PaperStoredRegistration.Model E r V (pre ++ x :: post) state := by rw [← he]; exact hm
    have hxy := changed_endpoints ins E x y V hs hins ha
    have hnew := PaperCachedRepair.update_correct ins E r x y V pre post state hseg succ pred
      hr hn hxy.2 hkeep ha hsucc hsn hpred hc hcnew
    simp only [dispatch,ite_eq_right hi,stateAfter]
    rw [active_eq ins E r x y V order pre post state hm hseg succ pred]
    exact ⟨(pre ++ [x]) ++ (PaperCachedRepair.update ins E r x y V pre post state hseg succ pred).suffix,hnew.1⟩

end DynamicLexBFS.PaperCachedFrontend
