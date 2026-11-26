module
public import FiniteRawProduct
public import WordHashFramedHistory

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashActualRawLaw
open WordHashLookupPacket WordHashSeedMetadata
open WordHashResizeMode (Edit)

theorem candidate_congr {width : Nat} (hw : 0<width) (bits left right : Word width)
    (hs : sample hw left=sample hw right) :
    WordHashProducerWords.candidate hw bits left=WordHashProducerWords.candidate hw bits right := by
  apply Prod.ext
  · rw [(WordHashProducerWords.candidate_refinement hw bits left).1,
      (WordHashProducerWords.candidate_refinement hw bits right).1,hs]
  · unfold WordHashProducerWords.candidate
    split <;> rfl

theorem produce_congr {width : Nat} (hw : 0<width) (state : WordHashArenaMode.State width)
    (fixed : WordHashSeedFixed.Fixed width) (left right : Word width) (hs : sample hw left=sample hw right) :
    WordHashProducerSelect.produce hw state fixed left=WordHashProducerSelect.produce hw state fixed right := by
  unfold WordHashProducerSelect.produce
  dsimp only
  split
  · rfl
  · rw [candidate_congr hw _ left right hs]

theorem step_congr {width : Nat} (hw : 0<width) (limit : Word width) (state : WordHashArenaMode.State width)
    (fixed : WordHashSeedFixed.Fixed width) (scratch : Packet width) (edit : Edit width)
    (left right : Word width) (hs : sample hw left=sample hw right) :
    WordHashFramedHistory.fixedStep hw limit state fixed scratch edit left=
      WordHashFramedHistory.fixedStep hw limit state fixed scratch edit right := by
  unfold WordHashFramedHistory.fixedStep
  rw [produce_congr hw state fixed left right hs]

theorem run_congr {width : Nat} (hw : 0<width) (limit : Word width) (state : WordHashArenaMode.State width)
    (fixed : WordHashSeedFixed.Fixed width) (scratch : Packet width) (edits : List (Edit width))
    (left right : List (Word width)) (hs : left.map (sample hw)=right.map (sample hw)) :
    WordHashFramedHistory.run hw limit state fixed scratch (edits.zip left)=
      WordHashFramedHistory.run hw limit state fixed scratch (edits.zip right) := by
  induction edits generalizing state fixed left right with
  | nil => rfl
  | cons edit rest ih =>
    cases left with
    | nil => cases right with
      | nil => rfl
      | cons raw tail => cases hs
    | cons lr ls => cases right with
      | nil => cases hs
      | cons rr rs =>
        simp only [List.map_cons,List.cons.injEq] at hs
        change (let next:=WordHashFramedHistory.fixedStep hw limit state fixed scratch edit lr
                let tail:=WordHashFramedHistory.run hw limit next.1.state next.2 scratch (rest.zip ls)
                (⟨tail.state,tail.fixed,next.1.work+tail.work,next.1.hashes+tail.hashes⟩ : WordHashMeasuredHistory.Result width))=
          (let next:=WordHashFramedHistory.fixedStep hw limit state fixed scratch edit rr
           let tail:=WordHashFramedHistory.run hw limit next.1.state next.2 scratch (rest.zip rs)
           (⟨tail.state,tail.fixed,next.1.work+tail.work,next.1.hashes+tail.hashes⟩ : WordHashMeasuredHistory.Result width))
        rw [step_congr hw limit state fixed scratch edit lr rr hs.1]
        have ht:=ih (WordHashFramedHistory.fixedStep hw limit state fixed scratch edit rr).1.state
          (WordHashFramedHistory.fixedStep hw limit state fixed scratch edit rr).2 ls rs hs.2
        dsimp only
        rw [ht]

-- The edit list is external and fixed independently of all sampled words.
-- There is one initial draw, followed by one draw for every edit.
def experiment {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (scratch : Packet width) (edits : List (Edit width)) : List (Word width) → Option (WordHashMeasuredHistory.Result width)
  | [] => none
  | initialRaw::draws =>
    (WordHashArenaInitialized.initial limit.val memory (WordHashSeededRequest.initialHash (sample hw initialRaw))).map
      (fun state=>WordHashFramedHistory.run hw limit state (WordHashSeedFixed.initialFixed hw (sample hw initialRaw)) scratch (edits.zip draws))

theorem experiment_congr {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (scratch : Packet width) (edits : List (Edit width)) (left right : List (Word width))
    (hs : left.map (sample hw)=right.map (sample hw)) :
    experiment hw limit memory scratch edits left=experiment hw limit memory scratch edits right := by
  cases left with
  | nil => cases right with
    | nil => rfl
    | cons raw rest => cases hs
  | cons lr ls => cases right with
    | nil => cases hs
    | cons rr rs =>
      simp only [List.map_cons,List.cons.injEq] at hs
      unfold experiment
      dsimp only
      rw [hs.1]
      cases hi : WordHashArenaInitialized.initial limit.val memory (WordHashSeededRequest.initialHash (sample hw rr)) with
      | none => rfl
      | some state =>
        simp only [Option.map_some]
        exact congrArg some (run_congr hw limit state _ scratch edits ls rs hs.2)

theorem sample_canonical {width : Nat} (hw : 0<width) (raw : Nat) (hr : raw<2^width) :
    sample hw (word width raw)=sample hw (word width (2*(raw/2))) := by
  apply Fin.ext
  dsimp only [sample]
  rw [word_value width raw hr,word_value width (2*(raw/2)) (by omega)]
  omega

theorem mapped_samples {width : Nat} (hw : 0<width) (world : List Nat) (hb : ∀ raw∈world,raw<2^width) :
    (world.map (word width)).map (sample hw)=
      ((world.map (fun raw=>2*(raw/2))).map (word width)).map (sample hw) := by
  induction world with
  | nil => rfl
  | cons raw rest ih =>
    have hh:=sample_canonical hw raw (hb raw List.mem_cons_self)
    have ht:=ih (by intro value hv;exact hb value (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons,hh,ht]

theorem experiment_canonical {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (scratch : Packet width) (edits : List (Edit width)) (fixedPrefix : List (Word width))
    (world : List Nat) (hb : ∀ raw∈world,raw<2^width) :
    experiment hw limit memory scratch edits (fixedPrefix++world.map (word width))=
      experiment hw limit memory scratch edits (fixedPrefix++(world.map (fun raw=>2*(raw/2))).map (word width)) := by
  apply experiment_congr
  simp only [List.map_append]
  rw [mapped_samples hw world hb]

theorem alphabet_split (width : Nat) (hw : 0<width) : 2^width=2*2^(width-1) := by
  have h:=WordHashMultiplyShift.power_split width 1 (by omega)
  simp only [Nat.pow_one] at h
  omega

theorem invariant_pushforward {width : Nat} (hw : 0<width) (fixedPrefix : List (Word width)) (draws : Nat)
    (cost : List (Word width) → Nat)
    (hc : ∀ left right,left.map (sample hw)=right.map (sample hw) → cost left=cost right) :
    FiniteRawProduct.total (2^width) draws (fun world=>cost (fixedPrefix++world.map (word width)))=
      2^draws*FiniteRawProduct.total (2^(width-1)) draws (fun seeds=>cost (fixedPrefix++seeds.map (fun seed=>word width (2*seed)))) := by
  let seedCost:=fun seeds : List Nat=>cost (fixedPrefix++seeds.map (fun seed=>word width (2*seed)))
  calc
    _ = FiniteRawProduct.total (2^width) draws (fun world=>seedCost (world.map (fun raw=>raw/2))) := by
      apply FiniteRawProduct.congr
      intro world hwld
      dsimp only [seedCost]
      apply hc
      simp only [List.map_append,List.map_map,Function.comp_def]
      have he:=mapped_samples hw world hwld.2
      simpa only [List.map_map,Function.comp_def] using congrArg (fun tail=>fixedPrefix.map (sample hw)++tail) he
    _ = _ := by
      rw [alphabet_split width hw]
      exact FiniteRawProduct.halves (2^(width-1)) draws seedCost

theorem prefix_pushforward {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (scratch : Packet width) (edits : List (Edit width)) (fixedPrefix : List (Word width)) (draws : Nat)
    (observe : Option (WordHashMeasuredHistory.Result width) → Nat) :
    FiniteRawProduct.total (2^width) draws (fun world=>observe (experiment hw limit memory scratch edits
      (fixedPrefix++world.map (word width))))=
      2^draws*FiniteRawProduct.total (2^(width-1)) draws (fun seeds=>observe (experiment hw limit memory scratch edits
        (fixedPrefix++seeds.map (fun seed=>word width (2*seed))))) := by
  let seedCost:=fun seeds : List Nat=>observe (experiment hw limit memory scratch edits
    (fixedPrefix++seeds.map (fun seed=>word width (2*seed))))
  calc
    _ = FiniteRawProduct.total (2^width) draws (fun world=>seedCost (world.map (fun raw=>raw/2))) := by
      apply FiniteRawProduct.congr
      intro world hwld
      have he:=experiment_canonical hw limit memory scratch edits fixedPrefix world hwld.2
      dsimp only [seedCost]
      simpa only [List.map_map,Function.comp_def] using congrArg observe he
    _ = _ := by
      rw [alphabet_split width hw]
      exact FiniteRawProduct.halves (2^(width-1)) draws seedCost

theorem mean_equivalence {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (scratch : Packet width) (edits : List (Edit width)) (fixedPrefix : List (Word width)) (draws bound : Nat)
    (observe : Option (WordHashMeasuredHistory.Result width) → Nat) :
    (FiniteRawProduct.total (2^width) draws (fun world=>observe (experiment hw limit memory scratch edits
      (fixedPrefix++world.map (word width))))≤bound*(2^width)^draws) ↔
    (FiniteRawProduct.total (2^(width-1)) draws (fun seeds=>observe (experiment hw limit memory scratch edits
      (fixedPrefix++seeds.map (fun seed=>word width (2*seed)))))≤bound*(2^(width-1))^draws) := by
  rw [prefix_pushforward hw limit memory scratch edits fixedPrefix draws observe,alphabet_split width hw,Nat.mul_pow]
  constructor
  · intro h
    apply Nat.le_of_mul_le_mul_left (c:=2^draws) _ (Nat.two_pow_pos draws)
    simpa only [Nat.mul_assoc,Nat.mul_left_comm] using h
  · intro h
    have hh:=Nat.mul_le_mul_left (2^draws) h
    simpa only [Nat.mul_assoc,Nat.mul_left_comm] using hh

theorem experiment_success {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (scratch : Packet width) (edits : List (Edit width)) (initialRaw : Word width) (draws : List (Word width))
    (hlen : draws.length=edits.length) (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ out,experiment hw limit memory scratch edits (initialRaw::draws)=some out ∧ out.hashes≤40*edits.length := by
  obtain ⟨state,hi,hstate,hfixed,hrep,hhash,hcost⟩:=
    WordHashFramedHistory.initialized_framed_controller hw limit memory initialRaw scratch (edits.zip draws) hl hspace
  refine ⟨WordHashFramedHistory.run hw limit state (WordHashSeedFixed.initialFixed hw (sample hw initialRaw)) scratch (edits.zip draws),?_,?_⟩
  · unfold experiment;dsimp only;rw [hi];rfl
  · simpa only [List.length_zip,hlen,Nat.min_self] using hhash

theorem logical_step_congr {width : Nat} (hw : 0<width) (limit : Word width) (state : WordHashArenaMode.State width)
    (fixed : WordHashSeedFixed.Fixed width) (edit : Edit width) (left right : Word width)
    (hs : sample hw left=sample hw right) :
    WordHashSeedFixed.fixedStep hw limit state fixed edit left=WordHashSeedFixed.fixedStep hw limit state fixed edit right := by
  unfold WordHashSeedFixed.fixedStep WordHashSeedProducer.produce
  rw [hs]

theorem trace_congr {width : Nat} (hw : 0<width) (limit : Word width) (state : WordHashArenaMode.State width)
    (fixed : WordHashSeedFixed.Fixed width) (edits : List (Edit width)) (left right : List (Word width))
    (hs : left.map (sample hw)=right.map (sample hw)) :
    WordHashSeedFixed.fixedTrace hw limit state fixed (edits.zip left)=
      WordHashSeedFixed.fixedTrace hw limit state fixed (edits.zip right) := by
  induction edits generalizing state fixed left right with
  | nil => rfl
  | cons edit rest ih =>
    cases left with
    | nil => cases right with
      | nil => rfl
      | cons raw tail => cases hs
    | cons lr ls => cases right with
      | nil => cases hs
      | cons rr rs =>
        simp only [List.map_cons,List.cons.injEq] at hs
        change (edit,(WordHashSeedProducer.select state (WordHashSeedFixed.read fixed)).getD 0,sample hw lr)::
          WordHashSeedFixed.fixedTrace hw limit (WordHashSeedFixed.fixedStep hw limit state fixed edit lr).1.state
            (WordHashSeedFixed.fixedStep hw limit state fixed edit lr).2 (rest.zip ls)=
          (edit,(WordHashSeedProducer.select state (WordHashSeedFixed.read fixed)).getD 0,sample hw rr)::
          WordHashSeedFixed.fixedTrace hw limit (WordHashSeedFixed.fixedStep hw limit state fixed edit rr).1.state
            (WordHashSeedFixed.fixedStep hw limit state fixed edit rr).2 (rest.zip rs)
        rw [hs.1,logical_step_congr hw limit state fixed edit lr rr hs.1,ih _ _ ls rs hs.2]

-- This is exactly the residual charge in initialized_framed_controller.
def bankCharge {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) : List (Word width) → Nat
  | [] => 0
  | initialRaw::draws =>
    ((WordHashArenaInitialized.initial limit.val memory (WordHashSeededRequest.initialHash (sample hw initialRaw))).map
      (fun state=>WordHashWordBankCalls.charge (WordHashWordControllerCalls.historyCalls limit state
        (WordHashSeededRequest.encode (WordHashSeedFixed.fixedTrace hw limit state
          (WordHashSeedFixed.initialFixed hw (sample hw initialRaw)) (edits.zip draws)))))).getD 0

theorem bank_charge_congr {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (left right : List (Word width)) (hs : left.map (sample hw)=right.map (sample hw)) :
    bankCharge hw limit memory edits left=bankCharge hw limit memory edits right := by
  cases left with
  | nil => cases right with
    | nil => rfl
    | cons raw rest => cases hs
  | cons lr ls => cases right with
    | nil => cases hs
    | cons rr rs =>
      simp only [List.map_cons,List.cons.injEq] at hs
      unfold bankCharge
      dsimp only
      rw [hs.1]
      cases hi : WordHashArenaInitialized.initial limit.val memory (WordHashSeededRequest.initialHash (sample hw rr)) with
      | none => rfl
      | some state =>
        simp only [Option.map_some,Option.getD_some]
        rw [trace_congr hw limit state _ edits ls rs hs.2]

theorem bank_charge_pushforward {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (fixedPrefix : List (Word width)) (draws : Nat) :
    FiniteRawProduct.total (2^width) draws (fun world=>bankCharge hw limit memory edits (fixedPrefix++world.map (word width)))=
      2^draws*FiniteRawProduct.total (2^(width-1)) draws
        (fun seeds=>bankCharge hw limit memory edits (fixedPrefix++seeds.map (fun seed=>word width (2*seed)))) :=
  invariant_pushforward hw fixedPrefix draws (bankCharge hw limit memory edits) (bank_charge_congr hw limit memory edits)

def selectedWork {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (scratch : Packet width) (edits : List (Edit width)) (world : List (Word width)) : Nat :=
  ((experiment hw limit memory scratch edits world).map (fun out=>out.work)).getD 0

theorem selected_world_bound {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (scratch : Packet width) (edits : List (Edit width)) (world : List (Word width))
    (hlen : world.length=edits.length+1) (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    selectedWork hw limit memory scratch edits world≤8810*edits.length+bankCharge hw limit memory edits world := by
  cases world with
  | nil => simp only [List.length_nil] at hlen;omega
  | cons initialRaw draws =>
    have hd : draws.length=edits.length:=by simp only [List.length_cons] at hlen;omega
    obtain ⟨state,hi,hstate,hfixed,hrep,hhash,hcost⟩:=
      WordHashFramedHistory.initialized_framed_controller hw limit memory initialRaw scratch (edits.zip draws) hl hspace
    unfold selectedWork experiment bankCharge
    dsimp only
    rw [hi]
    simpa only [Option.map_some,Option.getD_some,List.length_zip,hd,Nat.min_self] using hcost

theorem selected_product_bound {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (scratch : Packet width) (edits : List (Edit width)) (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    FiniteRawProduct.total (2^width) (edits.length+1)
      (fun world=>selectedWork hw limit memory scratch edits (world.map (word width)))≤
      (2^width)^(edits.length+1)*(8810*edits.length)+
        FiniteRawProduct.total (2^width) (edits.length+1)
          (fun world=>bankCharge hw limit memory edits (world.map (word width))) := by
  have h:=FiniteRawProduct.mono (2^width) (edits.length+1)
    (fun world=>selectedWork hw limit memory scratch edits (world.map (word width)))
    (fun world=>8810*edits.length+bankCharge hw limit memory edits (world.map (word width)))
    (by
      intro world hs
      exact selected_world_bound hw limit memory scratch edits _
        (by simpa only [List.length_map] using hs.1) hl hspace)
  rw [FiniteRawProduct.add,FiniteRawProduct.constant] at h
  exact h

end DynamicLexBFS.WordHashActualRawLaw
