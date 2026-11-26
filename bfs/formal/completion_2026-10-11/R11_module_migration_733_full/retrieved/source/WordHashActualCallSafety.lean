module
public import WordHashActualEpochCoordinates

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashActualCallSafety
open WordHashLookupPacket WordHashWordBankCalls WordHashArenaMode WordHashSeedMetadata
open WordHashResizeMode (Edit)

def Safe {width : Nat} (calls : List (Call width)) : Prop :=
  ∀ call∈calls,call.start+7*call.cap<2^width

theorem append_safe {width : Nat} (left right : List (Call width)) (hl : Safe left) (hr : Safe right) : Safe (left++right) := by
  intro call hc
  rcases List.mem_append.mp hc with hc|hc
  · exact hl call hc
  · exact hr call hc

theorem dual_safe {width : Nat} (os ns : Bool) (ob oc nb nc : Nat) (state : WordHashHeapMigration.State width)
    (oh : Word width → Fin oc) (nh : Word width → Fin nc) (key value : Word width)
    (ho : ob+7*oc<2^width) (hn : nb+7*nc<2^width) :
    Safe (WordHashWordMigrationCalls.dual os ns ob oc nb nc state oh nh key value) := by
  unfold WordHashWordMigrationCalls.dual
  dsimp only
  split <;> intro call hc <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  · subst call;exact hn
  · rcases hc with hc|hc
    · subst call;exact hn
    · subst call;exact ho

theorem transfer_safe {width : Nat} (os ns : Bool) (ob oc nb nc : Nat) (state : WordHashHeapMigration.State width)
    (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (ho : ob+7*oc<2^width) (hn : nb+7*nc<2^width) :
    Safe (WordHashWordMigrationCalls.transfer os ns ob oc nb nc state oh nh) := by
  unfold WordHashWordMigrationCalls.transfer
  dsimp only
  split
  · intro call hc;cases hc
  · exact dual_safe os ns ob oc nb nc _ oh nh _ _ ho hn

theorem batch_safe {width : Nat} (os ns : Bool) (ob oc nb nc : Nat)
    (oh : Word width → Fin oc) (nh : Word width → Fin nc) (remaining : Word width) (state : WordHashHeapMigration.State width)
    (ho : ob+7*oc<2^width) (hn : nb+7*nc<2^width) :
    Safe (WordHashWordMigrationCalls.batch os ns ob oc nb nc oh nh remaining state) := by
  generalize heq : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining state with
  | ind n ih =>
    subst n
    by_cases hz : remaining.val=0
    · rw [WordHashWordMigrationCalls.batch,dite_eq_left hz]
      intro call hc;cases hc
    · rw [WordHashWordMigrationCalls.batch,dite_eq_right hz]
      by_cases hc : state.oldCount.val=0
      · rw [ite_eq_left hc];intro call hm;cases hm
      · rw [ite_eq_right hc]
        apply append_safe
        · exact transfer_safe os ns ob oc nb nc state oh nh ho hn
        · exact ih (remaining.val-1) (by omega) _ _ (word_value width _ (by have h:=remaining.isLt;omega))

theorem put_safe {width : Nat} (os ns : Bool) (ob oc nb nc : Nat) (state : WordHashHeapMigration.State width)
    (oh : Word width → Fin oc) (nh : Word width → Fin nc) (key value : Word width)
    (ho : ob+7*oc<2^width) (hn : nb+7*nc<2^width) :
    Safe (WordHashWordScheduleCalls.put os ns ob oc nb nc state oh nh key value) := by
  unfold WordHashWordScheduleCalls.put
  dsimp only
  split
  · exact append_safe _ _ (dual_safe os ns ob oc nb nc state oh nh key value ho hn)
      (batch_safe os ns ob oc nb nc oh nh _ _ ho hn)
  · exact dual_safe os ns ob oc nb nc state oh nh key value ho hn

theorem erase_safe {width : Nat} (os ns : Bool) (ob oc nb nc : Nat) (state : WordHashHeapMigration.State width)
    (oh : Word width → Fin oc) (nh : Word width → Fin nc) (key : Word width)
    (ho : ob+7*oc<2^width) (hn : nb+7*nc<2^width) :
    Safe (WordHashWordScheduleCalls.erase os ns ob oc nb nc state oh nh key) := by
  intro call hc
  simp only [WordHashWordScheduleCalls.erase,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with hc|hc
  · subst call;exact ho
  · subst call;exact hn

theorem scheduled_erase_safe {width : Nat} (os ns : Bool) (ob oc nb nc : Nat) (state : WordHashHeapMigration.State width)
    (oh : Word width → Fin oc) (nh : Word width → Fin nc) (key : Word width)
    (ho : ob+7*oc<2^width) (hn : nb+7*nc<2^width) :
    Safe (WordHashWordScheduleCalls.scheduledErase os ns ob oc nb nc state oh nh key) :=
  append_safe _ _ (erase_safe os ns ob oc nb nc state oh nh key ho hn) (batch_safe os ns ob oc nb nc oh nh _ _ ho hn)

theorem normalized_safe {width : Nat} (limit : Nat) (state : State width) (edit : Edit width) (ho : Owned limit state) :
    Safe (WordHashWordCoreCalls.normalizedCalls limit state edit) := by
  cases hl : state.layout with
  | single cap bucketHash slot =>
    have hc : (WordHashArena.get state.arena slot).val=cap:=by
      have h : 0<cap ∧ (WordHashArena.get state.arena slot).val=cap ∧ (WordHashArena.get state.arena (!slot)).val=0:=by
        simpa only [Claims,hl] using ho.2.2
      exact h.2.1
    have hb : cap≤limit:=hc ▸ claimed_bound limit state.arena slot ho.1
    have hf:=WordHashWordArenaCore.strict_end limit cap slot hb ho.2.1
    cases edit <;> intro call hm <;>
      simp only [WordHashWordCoreCalls.normalizedCalls,hl,List.mem_cons,List.not_mem_nil,or_false] at hm <;>
      subst call <;> exact hf
  | active oc nc oh nh os ns =>
    have hc : Claims state.arena (.active oc nc oh nh os ns):=by simpa only [hl] using ho.2.2
    have hob : oc≤limit:=hc.2.2.2.1 ▸ claimed_bound limit state.arena os ho.1
    have hnb : nc≤limit:=hc.2.2.2.2 ▸ claimed_bound limit state.arena ns ho.1
    have hof:=WordHashWordArenaCore.strict_end limit oc os hob ho.2.1
    have hnf:=WordHashWordArenaCore.strict_end limit nc ns hnb ho.2.1
    cases edit with
    | put key value => simpa only [WordHashWordCoreCalls.normalizedCalls,hl] using put_safe os ns _ oc _ nc (dualState state) oh nh key value hof hnf
    | erase key => simpa only [WordHashWordCoreCalls.normalizedCalls,hl] using scheduled_erase_safe os ns _ oc _ nc (dualState state) oh nh key hof hnf

theorem core_safe {width : Nat} (limit : Nat) (state : State width) (edit : Edit width) (ho : Owned limit state) :
    Safe (WordHashWordCoreCalls.calls limit state edit) := by
  unfold WordHashWordCoreCalls.calls
  rw [(WordHashWordArenaCore.normalize_refinement state).1]
  exact normalized_safe limit _ edit (normalize_owned limit state ho)

theorem step_safe {width : Nat} (limit : Word width) (state : State width) (edit : Edit width)
    (supply : Option (WordHashWordPreparation.Request width)) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) :
    Safe (WordHashWordControllerCalls.stepCalls limit state edit supply) := by
  have hp:=(WordHashWordPreparation.prepare_refinement limit state supply ho contents hv).1
  unfold WordHashWordControllerCalls.stepCalls
  cases he : (WordHashWordPreparation.prepare limit state supply).1 with
  | none => intro call hc;cases hc
  | some prepared =>
    have hi : WordHashArenaController.prepare limit.val state (supply.map WordHashWordPreparation.decode)=some prepared:=hp.symm.trans he
    have hd:=WordHashArenaController.prepare_sound limit.val state ho contents hv hb _ prepared hi
    exact core_safe limit.val prepared edit hd.1

theorem history_safe {width : Nat} (limit : Word width) (state : State width)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width))) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) :
    Safe (WordHashWordControllerCalls.historyCalls limit state requests) := by
  induction requests generalizing state contents with
  | nil => intro call hc;cases hc
  | cons input rest ih =>
    rcases input with ⟨edit,supply⟩
    have hp:=WordHashWordPreparation.step_correct limit state edit supply ho contents hv hb
    exact append_safe _ _ (step_safe limit state edit supply contents ho hv hb)
      (ih _ _ hp.1 hp.2.1 hp.2.2.1)

theorem initialized_safe {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (initialRaw : Word width) (edits : List (Edit width)) (draws : List (Word width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val memory (WordHashSeededRequest.initialHash (sample hw initialRaw))=some state ∧
      Safe (WordHashWordControllerCalls.historyCalls limit state (WordHashActualCallSkeleton.requests hw limit state initialRaw edits draws)) := by
  obtain ⟨state,hi,ho,hv,hb⟩:=WordHashArenaInitialized.initial_correct limit.val memory
    (WordHashSeededRequest.initialHash (sample hw initialRaw)) hl hspace
  exact ⟨state,hi,history_safe limit state _ (fun _=>none) ho hv hb⟩

end DynamicLexBFS.WordHashActualCallSafety
