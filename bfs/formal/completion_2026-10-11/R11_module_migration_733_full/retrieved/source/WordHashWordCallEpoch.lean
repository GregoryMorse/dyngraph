module
public import WordHashWordControllerCalls
public import WordHashWordEpochHistory

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordCallEpoch
open WordHashLookupPacket WordHashWordBankCalls WordHashArenaEpoch WordHashArenaMode
open WordHashResizeMode (Edit)

def CallsTagged {width : Nat} (catalog : Catalog width) (names : Names) (calls : List (Call width)) : Prop :=
  ∀ call∈calls,catalog (names call.lane)=some ⟨call.cap,call.hash⟩

theorem append_tagged {width : Nat} (catalog : Catalog width) (names : Names) (left right : List (Call width))
    (hl : CallsTagged catalog names left) (hr : CallsTagged catalog names right) :
    CallsTagged catalog names (left++right) := by
  intro call hc
  rcases List.mem_append.mp hc with hc|hc
  · exact hl call hc
  · exact hr call hc

theorem dual_tagged {width : Nat} (catalog : Catalog width) (names : Names)
    (os ns : Bool) (ob oc nb nc : Nat) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (state : WordHashHeapMigration.State width) (key value : Word width)
    (ho : catalog (names os)=some ⟨oc,oh⟩) (hn : catalog (names ns)=some ⟨nc,nh⟩) :
    CallsTagged catalog names (WordHashWordMigrationCalls.dual os ns ob oc nb nc state oh nh key value) := by
  unfold WordHashWordMigrationCalls.dual
  dsimp only
  split <;> intro call hc <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  · subst call;exact hn
  · rcases hc with hc|hc
    · subst call;exact hn
    · subst call;exact ho

theorem transfer_tagged {width : Nat} (catalog : Catalog width) (names : Names)
    (os ns : Bool) (ob oc nb nc : Nat) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (state : WordHashHeapMigration.State width)
    (ho : catalog (names os)=some ⟨oc,oh⟩) (hn : catalog (names ns)=some ⟨nc,nh⟩) :
    CallsTagged catalog names (WordHashWordMigrationCalls.transfer os ns ob oc nb nc state oh nh) := by
  unfold WordHashWordMigrationCalls.transfer
  dsimp only
  split
  · intro call hc;cases hc
  · exact dual_tagged catalog names os ns ob oc nb nc oh nh _ _ _ ho hn

theorem batch_tagged {width : Nat} (catalog : Catalog width) (names : Names)
    (os ns : Bool) (ob oc nb nc : Nat) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (remaining : Word width) (state : WordHashHeapMigration.State width)
    (ho : catalog (names os)=some ⟨oc,oh⟩) (hn : catalog (names ns)=some ⟨nc,nh⟩) :
    CallsTagged catalog names (WordHashWordMigrationCalls.batch os ns ob oc nb nc oh nh remaining state) := by
  generalize he : remaining.val=n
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
        apply append_tagged
        · exact transfer_tagged catalog names os ns ob oc nb nc oh nh state ho hn
        · apply ih (remaining.val-1) (by omega) _ _
          exact word_value width _ (by have h:=remaining.isLt;omega)

theorem erase_tagged {width : Nat} (catalog : Catalog width) (names : Names)
    (os ns : Bool) (ob oc nb nc : Nat) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (state : WordHashHeapMigration.State width) (key : Word width)
    (ho : catalog (names os)=some ⟨oc,oh⟩) (hn : catalog (names ns)=some ⟨nc,nh⟩) :
    CallsTagged catalog names (WordHashWordScheduleCalls.erase os ns ob oc nb nc state oh nh key) := by
  intro call hc
  simp only [WordHashWordScheduleCalls.erase,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with hc|hc
  · subst call;exact ho
  · subst call;exact hn

theorem put_tagged {width : Nat} (catalog : Catalog width) (names : Names)
    (os ns : Bool) (ob oc nb nc : Nat) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (state : WordHashHeapMigration.State width) (key value : Word width)
    (ho : catalog (names os)=some ⟨oc,oh⟩) (hn : catalog (names ns)=some ⟨nc,nh⟩) :
    CallsTagged catalog names (WordHashWordScheduleCalls.put os ns ob oc nb nc state oh nh key value) := by
  unfold WordHashWordScheduleCalls.put
  dsimp only
  split
  · exact append_tagged catalog names _ _ (dual_tagged catalog names os ns ob oc nb nc oh nh state key value ho hn)
      (batch_tagged catalog names os ns ob oc nb nc oh nh _ _ ho hn)
  · exact dual_tagged catalog names os ns ob oc nb nc oh nh state key value ho hn

theorem scheduled_erase_tagged {width : Nat} (catalog : Catalog width) (names : Names)
    (os ns : Bool) (ob oc nb nc : Nat) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (state : WordHashHeapMigration.State width) (key : Word width)
    (ho : catalog (names os)=some ⟨oc,oh⟩) (hn : catalog (names ns)=some ⟨nc,nh⟩) :
    CallsTagged catalog names (WordHashWordScheduleCalls.scheduledErase os ns ob oc nb nc state oh nh key) := by
  exact append_tagged catalog names _ _ (erase_tagged catalog names os ns ob oc nb nc oh nh state key ho hn)
    (batch_tagged catalog names os ns ob oc nb nc oh nh _ _ ho hn)

theorem normalized_tagged {width : Nat} (limit : Nat) (catalog : Catalog width) (names : Names)
    (state : State width) (edit : Edit width) (ht : Tagged catalog names state) :
    CallsTagged catalog names (WordHashWordCoreCalls.normalizedCalls limit state edit) := by
  cases hl : state.layout with
  | single cap hash slot =>
    have hh : catalog (names slot)=some ⟨cap,hash⟩:=by simpa only [Tagged,hl] using ht
    cases edit with
    | put key value =>
      intro call hc
      simp only [WordHashWordCoreCalls.normalizedCalls,hl,List.mem_cons,List.not_mem_nil,or_false] at hc
      subst call;exact hh
    | erase key =>
      intro call hc
      simp only [WordHashWordCoreCalls.normalizedCalls,hl,List.mem_cons,List.not_mem_nil,or_false] at hc
      subst call;exact hh
  | active oc nc oh nh os ns =>
    have hh : catalog (names os)=some ⟨oc,oh⟩ ∧ catalog (names ns)=some ⟨nc,nh⟩:=by simpa only [Tagged,hl] using ht
    cases edit with
    | put key value =>
      simpa only [WordHashWordCoreCalls.normalizedCalls,hl] using put_tagged catalog names os ns _ oc _ nc oh nh (dualState state) key value hh.1 hh.2
    | erase key =>
      simpa only [WordHashWordCoreCalls.normalizedCalls,hl] using scheduled_erase_tagged catalog names os ns _ oc _ nc oh nh (dualState state) key hh.1 hh.2

theorem core_calls_tagged {width : Nat} (limit : Nat) (catalog : Catalog width) (names : Names)
    (state : State width) (edit : Edit width) (ht : Tagged catalog names state) :
    CallsTagged catalog names (WordHashWordCoreCalls.calls limit state edit) := by
  unfold WordHashWordCoreCalls.calls
  rw [(WordHashWordArenaCore.normalize_refinement state).1]
  exact normalized_tagged limit catalog names _ edit (normalize_tagged catalog names state ht)

theorem step_calls_tagged {width : Nat} (limit : Word width) (next : Nat) (state : State width) (edit : Edit width)
    (supply : Option (WordHashWordPreparation.Request width)) (catalog : Catalog width) (names : Names)
    (contents : Nat → Option Nat) (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (ht : Tagged catalog names state) (hf : Fresh next catalog) :
    CallsTagged (recordCatalog next (WordHashWordEpochHistory.wordBirth limit state supply) catalog)
      (recordNames next (WordHashWordEpochHistory.wordBirth limit state supply) names)
      (WordHashWordControllerCalls.stepCalls limit state edit supply) := by
  rw [WordHashWordEpochHistory.word_birth_refinement limit state supply contents ho hv]
  have hp:=prepare_tagged limit.val next state (supply.map WordHashWordPreparation.decode) catalog names ho ht hf
  have he:=(WordHashWordPreparation.prepare_refinement limit state supply ho contents hv).1
  unfold WordHashWordControllerCalls.stepCalls
  rw [he]
  cases hs : WordHashArenaController.prepare limit.val state (supply.map WordHashWordPreparation.decode) with
  | none => intro call hc;cases hc
  | some prepared =>
    simp only [hs,OptionalTagged] at hp
    exact core_calls_tagged limit.val _ _ prepared edit hp

end DynamicLexBFS.WordHashWordCallEpoch
