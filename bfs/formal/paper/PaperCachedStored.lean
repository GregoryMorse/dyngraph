module
public import PaperActiveStored
public import PaperActiveCache

@[expose] public section

/-! D2/D3 / S03.cost: LEX:thm:complexity, extra:cache and mixed_sequences.
The cached caller executes the accepted stored graph update, rather than
leaving it beside the initialized pipeline. No future cache is supplied. -/
namespace DynamicLexBFS.PaperCachedStored
open PaperVerifierMeter PaperFirstHitPass Completion IndexedCost
variable {α : Type} [DecidableEq α]

def active (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (graph : PaperGraphIndex.State α) (state : PaperStoredRegistration.State α)
    (hm : PaperStoredRegistration.Model E r V order state) :
    Result (PaperGraphIndex.State α × List α × PaperStoredRegistration.State α × List α) :=
  let core := state.base.base.base.core
  let T := (core.globalOrder.position x).getD 0
  let up := PaperActiveCache.ascend core.machine.base.certificate.heap T (core.registered+3) state.tip
  let changed := PaperActiveStored.update state.base (PaperLexCore.model_supported E r V order state.base hm.1)
    ins x y r graph
  let walked := PaperActiveCache.descend changed.value.2.2.1.base.base.core.machine.base.certificate.heap
    (core.registered+3) up.value
  let normalized := PaperActiveCache.normalize changed.value.2.2.1.base.base.core.machine walked.value
  ⟨(changed.value.1,changed.value.2.1,
      ⟨PaperCachedInitialize.install changed.value.2.2.1 normalized.value.1,normalized.value.2⟩,changed.value.2.2.2),
    up.words+changed.words+walked.words+normalized.words+128,
    up.requests+changed.requests+walked.requests+normalized.requests+1⟩

theorem raw_eq (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (graph : PaperGraphIndex.State α) (state : PaperStoredRegistration.State α)
    (hm : PaperStoredRegistration.Model E r V order state) :
    (PaperActiveStored.update state.base (PaperLexCore.model_supported E r V order state.base hm.1) ins x y r graph).value.2=
      (PaperActiveGraph.update state.base (PaperLexCore.model_supported E r V order state.base hm.1) ins x y r
        (neighbors (PaperGraphIndex.edit ins graph x y).value.outgoing)
        (neighbors (PaperGraphIndex.edit ins graph x y).value.incoming)).value := by
  simp only [PaperActiveStored.update,PaperOuterModel.lift,PaperActiveGraph.update,PaperActiveStored.core_refines]

theorem active_eq (ins : Bool) (E : α → α → Bool) (r x y : α) (V order pre post : List α)
    (graph : PaperGraphIndex.State α) (state : PaperStoredRegistration.State α)
    (hm : PaperStoredRegistration.Model E r V order state)
    (hseg : PaperStoredRegistration.Model E r V (pre++x::post) state) :
    (active ins E r x y V order graph state hm).value.2=
      (PaperActiveCache.update ins E r x y V pre post state hseg
        (neighbors (PaperGraphIndex.edit ins graph x y).value.outgoing)
        (neighbors (PaperGraphIndex.edit ins graph x y).value.incoming)).value := by
  have he := raw_eq ins E r x y V order graph state hm
  have hfirst := congrArg Prod.fst he
  have hstate := congrArg (fun out : List α × PaperLexCore.State α × List α => out.2.1) he
  have hdeleted := congrArg (fun out : List α × PaperLexCore.State α × List α => out.2.2) he
  simp only [active,PaperActiveCache.update,hfirst,hstate,hdeleted]

theorem cost_replacement (ins : Bool) (E : α → α → Bool) (r x y : α) (V order pre post : List α)
    (graph : PaperGraphIndex.State α) (state : PaperStoredRegistration.State α)
    (hm : PaperStoredRegistration.Model E r V order state)
    (hseg : PaperStoredRegistration.Model E r V (pre++x::post) state) :
    units (active ins E r x y V order graph state hm)≤
      units (PaperActiveStored.update state.base (PaperLexCore.model_supported E r V order state.base hm.1) ins x y r graph)+
      units (PaperActiveCache.update ins E r x y V pre post state hseg
        (neighbors (PaperGraphIndex.edit ins graph x y).value.outgoing)
        (neighbors (PaperGraphIndex.edit ins graph x y).value.incoming)) := by
  have he := raw_eq ins E r x y V order graph state hm
  have hstate := congrArg (fun out : List α × PaperLexCore.State α × List α => out.2.1) he
  simp only [active,PaperActiveCache.update,hstate,units]
  omega

theorem correct_bound (ins : Bool) (E : α → α → Bool) (r x y : α) (V order pre post : List α)
    (graph : PaperGraphIndex.State α) (state : PaperStoredRegistration.State α)
    (hm : PaperStoredRegistration.Model E r V order state)
    (hseg : PaperStoredRegistration.Model E r V (pre++x::post) state)
    (hg : PaperGraphIndex.Model E graph) (hr : r∈V) (hn : V.Nodup) (hy : y∈V)
    (hkeep : y∉pre++[x]) (ha : E x y = !ins) (hcold : Closed E V) (hcnew : Closed (Dynamic.update ins E x y) V) :
    let U := remaining V (pre++[x])
    let edited := (PaperGraphIndex.edit ins graph x y).value
    let out := active ins E r x y V order graph state hm
    PaperGraphIndex.Model (Dynamic.update ins E x y) out.value.1 ∧
    PaperStoredRegistration.Model (Dynamic.update ins E x y) r V ((pre++[x])++out.value.2.1) out.value.2.2.1 ∧
    units out≤576460752303423488*(U.length+
      mass (fun v => (neighbors edited.outgoing v).length) U+mass (fun v => (neighbors edited.incoming v).length) U) := by
  let edited := (PaperGraphIndex.edit ins graph x y).value
  let succ := neighbors edited.outgoing
  let pred := neighbors edited.incoming
  have hgnew := (PaperGraphIndex.edit_correct_bound ins graph E x y hg).1
  have hi := PaperGraphRead.row_inputs edited (Dynamic.update ins E x y) hgnew
  have hc := PaperActiveCache.correct_client_bound ins E r x y V pre post state hseg succ pred
    hr hn hy hkeep ha hi.1 hi.2.1 hi.2.2 hcold hcnew
  have hb := PaperActiveStored.update_correct_bound ins E r x y V pre post state.base graph hseg.1 hg
    hr hn hy hkeep ha hcnew
  have he := active_eq ins E r x y V order pre post graph state hm hseg
  have ht := cost_replacement ins E r x y V order pre post graph state hm hseg
  refine ⟨hgnew,?_,?_⟩
  · rw [he];exact hc.1
  · have hp := PaperDegrees.remaining_positive x y V pre hy hkeep
    dsimp only [succ,pred,edited] at hc
    dsimp only at hb ht
    omega

end DynamicLexBFS.PaperCachedStored
