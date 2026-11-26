module
public import SelfcoreLiteralChainCanonicalChildLabels

@[expose] public section

/-! Original physical body extraction and assembly through the COMPLETE
arbitrary-length literal chain. The decoder removes each actual singleton
shell carrier and retains its canonical child, with no prefix bound. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreWholeChainOriginalEmbedding : (levels : List SelfcoreLiteralMLevel) →
    (state : SelfcoreNativeChainState (levels.length+1)) →
    (code : SelfcoreLiteralNativeChainCode levels state) → state.carrier →
      (selfcoreLiteralNativeChainProduce levels state code).carrier
  | [],_state,_code,a => a
  | level::remaining,state,code,a =>
    selfcoreWholeChainOriginalEmbedding remaining
      (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd
      (selfcoreLiteralNativeChainOldEmbedding level remaining state code.fst a)
termination_by structural levels => levels

noncomputable def selfcoreWholeChainOriginalDecode : (levels : List SelfcoreLiteralMLevel) →
    (state : SelfcoreNativeChainState (levels.length+1)) →
    (code : SelfcoreLiteralNativeChainCode levels state) →
      (selfcoreLiteralNativeChainProduce levels state code).carrier → Option state.carrier
  | [],_state,_code,a => some a
  | level::remaining,state,code,a =>
    match selfcoreWholeChainOriginalDecode remaining
        (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd a with
    | none => none
    | some physical => match physical.val with
      | .inl _ => none
      | .inr old => some old
termination_by structural levels => levels

theorem selfcore_WHOLE_chain_original_decode_embedding
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (a : state.carrier) :
    selfcoreWholeChainOriginalDecode levels state code (selfcoreWholeChainOriginalEmbedding levels state code a)=some a := by
  induction levels with
  | nil => rfl
  | cons level remaining ih =>
    change (match selfcoreWholeChainOriginalDecode remaining
        (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd
        (selfcoreWholeChainOriginalEmbedding remaining
          (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd
          (selfcoreLiteralNativeChainOldEmbedding level remaining state code.fst a)) with
      | none => none
      | some physical => match physical.val with
        | .inl _ => none
        | .inr old => some old)=some a
    rw [ih]
    rfl

theorem selfcore_WHOLE_chain_original_decode_exact_inverse
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state)
    (v : (selfcoreLiteralNativeChainProduce levels state code).carrier) (a : state.carrier) :
    selfcoreWholeChainOriginalDecode levels state code v=some a ↔
      v=selfcoreWholeChainOriginalEmbedding levels state code a := by
  constructor
  · induction levels with
    | nil => exact Option.some.inj
    | cons level remaining ih =>
      intro decoded
      change (match selfcoreWholeChainOriginalDecode remaining
          (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd v with
        | none => none
        | some physical => match physical.val with
          | .inl _ => none
          | .inr old => some old)=some a at decoded
      split at decoded
      · cases decoded
      · rename_i physical same
        rcases physical with ⟨physical,survives⟩
        cases physical with
        | inl q => cases decoded
        | inr old =>
          have oldEq := Option.some.inj decoded
          subst old
          exact ih (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd v
            (selfcoreLiteralNativeChainOldEmbedding level remaining state code.fst a) same
  · intro same
    subst v
    exact selfcore_WHOLE_chain_original_decode_embedding levels state code a

theorem selfcore_WHOLE_chain_original_body_edges_iff
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (a b : state.carrier) :
    state.returned.graph.val (some a) (some b) ↔
      (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val
        (some (selfcoreWholeChainOriginalEmbedding levels state code a))
        (some (selfcoreWholeChainOriginalEmbedding levels state code b)) := by
  induction levels with
  | nil => exact Iff.rfl
  | cons level remaining ih =>
    exact (selfcore_literal_native_chain_advance_old_body_edges_iff level remaining state code.fst a b).trans
      (ih (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd
        (selfcoreLiteralNativeChainOldEmbedding level remaining state code.fst a)
        (selfcoreLiteralNativeChainOldEmbedding level remaining state code.fst b))

theorem selfcore_WHOLE_chain_original_mark_forward_and_inverse
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) :
    selfcoreWholeChainOriginalEmbedding levels state code state.mark=
      (selfcoreLiteralNativeChainProduce levels state code).mark ∧
    selfcoreWholeChainOriginalDecode levels state code
      (selfcoreLiteralNativeChainProduce levels state code).mark=some state.mark := by
  have mark : selfcoreWholeChainOriginalEmbedding levels state code state.mark=
      (selfcoreLiteralNativeChainProduce levels state code).mark := by
    induction levels with
    | nil => rfl
    | cons level remaining ih =>
      exact ih (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd
  exact ⟨mark,mark ▸ selfcore_WHOLE_chain_original_decode_embedding levels state code state.mark⟩

noncomputable def selfcoreWholeChainOriginalBodyLabels
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) :
    LabelIso state.carrier {v : (selfcoreLiteralNativeChainProduce levels state code).carrier //
      ∃ a : state.carrier, selfcoreWholeChainOriginalDecode levels state code v=some a} := by
  let embed := selfcoreWholeChainOriginalEmbedding levels state code
  let decode := selfcoreWholeChainOriginalDecode levels state code
  let recover := fun v : {v : (selfcoreLiteralNativeChainProduce levels state code).carrier // ∃ a,decode v=some a} =>
    Classical.choose v.property
  refine ⟨fun a => ⟨embed a,⟨a,selfcore_WHOLE_chain_original_decode_embedding levels state code a⟩⟩,recover,?_,?_⟩
  · intro a
    have selected := Classical.choose_spec (show ∃ old,decode (embed a)=some old from
      ⟨a,selfcore_WHOLE_chain_original_decode_embedding levels state code a⟩)
    dsimp only [decode,embed] at selected
    exact (Option.some.inj ((selfcore_WHOLE_chain_original_decode_embedding levels state code a).symm.trans selected)).symm
  · intro v
    exact Subtype.ext ((selfcore_WHOLE_chain_original_decode_exact_inverse levels state code v.val (recover v)).mp
      (Classical.choose_spec v.property)).symm

noncomputable def selfcoreWholeChainOriginalBodyGraphIso
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) :
  GraphIso (fun a b => state.returned.graph.val (some a) (some b))
    (inducedRelation (fun a b => (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) (some b))
      (fun v => ∃ a : state.carrier,selfcoreWholeChainOriginalDecode levels state code v=some a)) := by
  let labels := selfcoreWholeChainOriginalBodyLabels levels state code
  exact ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,
    selfcore_WHOLE_chain_original_body_edges_iff levels state code⟩

end ReducibleFlow.Formal

