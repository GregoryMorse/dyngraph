module
public import WordHashActualCallFamily

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashActualBankMean
open WordHashLookupPacket WordHashSeedMetadata WordHashMultiplyShift
open WordHashResizeMode (Edit)

def scalar (width bits seed : Nat) (key : Word width) : Nat :=
  (((2*seed+1)*key.val)%(2^width))/(2^(width-bits))

theorem raw_collision_mean {width : Nat} (hw : 0<width) (bits : Nat) (hb : bits≤width)
    (query key : Word width) (hne : query≠key) :
    2^bits*FiniteHashSums.total (2^width) (fun raw=>
      if scalar width bits (sample hw (word width raw)).val query=scalar width bits (sample hw (word width raw)).val key then 1 else 0)≤2*2^width := by
  let cost:=fun seed=>if hs : seed<2^(width-1) then
    (if hash bits hw hb ⟨seed,hs⟩ query=hash bits hw hb ⟨seed,hs⟩ key then 1 else 0) else 0
  have he : FiniteHashSums.total (2^width) (fun raw=>
      if scalar width bits (sample hw (word width raw)).val query=scalar width bits (sample hw (word width raw)).val key then 1 else 0)=
      FiniteHashSums.total (2^width) (fun raw=>cost (raw/2)) := by
    apply FiniteHashSums.total_congr
    intro raw hr
    have hs : raw/2<2^(width-1):=by have h:=WordHashActualRawLaw.alphabet_split width hw;omega
    dsimp only [cost]
    rw [dite_eq_left hs]
    simp only [scalar,sample,word_value width raw hr,WordHashMultiplyShift.hash,WordHashMultiplyShift.multiplier,Fin.ext_iff]
  rw [he,raw_seed_uniform width hw cost]
  have hc:=WordHashMultiplyShiftUniversal.uniform_collision_factor_two bits hw hb query key hne
  have hm : FiniteHashSums.total (2^(width-1)) cost=WordHashMultiplyShiftUniversal.collisionCount bits hw hb query key:=rfl
  rw [hm]
  calc
    _ = 2*(2^bits*WordHashMultiplyShiftUniversal.collisionCount bits hw hb query key) := by ac_rfl
    _ ≤ 2*(2*2^(width-1)) := Nat.mul_le_mul_left 2 hc.2
    _ = 2*2^width := by rw [←WordHashActualRawLaw.alphabet_split width hw]

def refDraws {width : Nat} (edits : List (Edit width)) : List (Word width) := List.replicate edits.length (word width 0)

def refCalls {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width) (edits : List (Edit width)) :=
  WordHashActualCallFamily.calls hw limit memory edits (word width 0::refDraws edits)

theorem middle_sample {width : Nat} (hw : 0<width) (first last : List (Word width)) (selected : Word width) :
    ((first++selected::last).map (sample hw))[first.length]?=some (sample hw selected) := by
  induction first with
  | nil => rfl
  | cons head tail ih => exact ih

theorem world_hash {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (world : List (Word width)) (hlen : world.length=edits.length+1)
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) (index : Nat) (reference : WordHashWordCallEpochHistory.Entry width)
    (spec : WordHashSeededRequest.Spec width) (he : (refCalls hw limit memory edits)[index]?=some reference)
    (hm : WordHashSeededRequest.Matches spec ⟨reference.2.cap,reference.2.hash⟩)
    (selected : Seed width) (hc : (world.map (sample hw))[reference.1]?=some selected) (key : Word width) :
    WordHashActualCallFamily.hashAt hw limit memory edits world index key=scalar width spec.1 selected.val key := by
  cases world with
  | nil => simp only [List.length_nil] at hlen;omega
  | cons initialRaw draws =>
    have hd : draws.length=edits.length:=by simp only [List.length_cons] at hlen;omega
    exact WordHashActualCallFamily.indexed_hash_coordinate hw limit memory edits initialRaw (word width 0) draws (refDraws edits)
      hd (by simp only [refDraws,List.length_replicate]) hl hspace index reference spec he hm selected hc key

theorem prefix_pair_mean {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (first last : List (Word width)) (hlength : first.length+last.length=edits.length)
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) (index : Nat) (reference : WordHashWordCallEpochHistory.Entry width)
    (spec : WordHashSeededRequest.Spec width) (he : (refCalls hw limit memory edits)[index]?=some reference)
    (hm : WordHashSeededRequest.Matches spec ⟨reference.2.cap,reference.2.hash⟩) (hc : first.length=reference.1)
    (query key : Word width) (hne : query≠key) :
    reference.2.cap*FiniteHashSums.total (2^width) (fun raw=>if
      WordHashActualCallFamily.hashAt hw limit memory edits (first++word width raw::last) index query=
      WordHashActualCallFamily.hashAt hw limit memory edits (first++word width raw::last) index key then 1 else 0)≤2*2^width := by
  have hh : ∀ raw query,WordHashActualCallFamily.hashAt hw limit memory edits (first++word width raw::last) index query=
      scalar width spec.1 (sample hw (word width raw)).val query:=by
    intro raw query
    exact world_hash hw limit memory edits (first++word width raw::last)
      (by simp only [List.length_append,List.length_cons];omega) hl hspace index reference spec he hm
      (sample hw (word width raw)) (by rw [←hc];exact middle_sample hw first last (word width raw)) query
  obtain ⟨good,hcap,hhash⟩:=hm
  dsimp only at hcap
  simp only [hh,hcap]
  exact raw_collision_mean hw spec.1 (Nat.le_of_lt good.2) query key hne

theorem unit_weighted {α : Type} (cost : α → Nat) (seeds : List α) :
    WeightedPrimitiveCost.weighted (fun _=>1) cost seeds=(seeds.map cost).sum := by
  induction seeds with
  | nil => rfl
  | cons head tail ih => simp only [WeightedPrimitiveCost.weighted,List.map_cons,List.sum_cons,Nat.one_mul,ih]

theorem unit_mass {α : Type} (seeds : List α) : WeightedPrimitiveCost.mass (fun _=>1) seeds=seeds.length := by
  induction seeds with
  | nil => rfl
  | cons head tail ih => simp only [WeightedPrimitiveCost.mass,List.length_cons,ih];omega

def probe {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (world : List (Word width)) (index : Nat) (names : List Nat) (query : Word width) : Nat :=
  WordHashCollisionCandidates.collisions
    (fun name=>WordHashActualCallFamily.hashAt hw limit memory edits world index (word width name)) query.val names

theorem prefix_probe_mean {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (first last : List (Word width)) (hlength : first.length+last.length=edits.length)
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) (index : Nat) (reference : WordHashWordCallEpochHistory.Entry width)
    (spec : WordHashSeededRequest.Spec width) (he : (refCalls hw limit memory edits)[index]?=some reference)
    (hm : WordHashSeededRequest.Matches spec ⟨reference.2.cap,reference.2.hash⟩) (hc : first.length=reference.1)
    (names : List Nat) (hn : names.length≤reference.2.cap) (hb : ∀ name∈names,name<2^width) (query : Word width) :
    FiniteHashSums.total (2^width) (fun raw=>probe hw limit memory edits (first++word width raw::last) index names query)≤2*2^width := by
  let hash:=fun raw name=>WordHashActualCallFamily.hashAt hw limit memory edits (first++word width raw::last) index (word width name)
  have hcap : 0<reference.2.cap:=by have h:=(reference.2.hash (word width 0)).isLt;omega
  have hu : ∀ name∈names,name≠query.val → reference.2.cap*WeightedPrimitiveCost.weighted (fun _=>1)
      (WordHashBucketMean.collision hash query.val name) (List.range (2^width))≤2*WeightedPrimitiveCost.mass (fun _=>1) (List.range (2^width)):=by
    intro name hmemb hneq
    have hd : word width name≠query:=by
      intro heq
      have hv:=congrArg Fin.val heq
      rw [word_value width name (hb name hmemb)] at hv
      exact hneq hv
    have hp:=prefix_pair_mean hw limit memory edits first last hlength hl hspace index reference spec he hm hc (word width name) query hd
    have hq : word width query.val=query:=Fin.ext (word_value width query.val query.isLt)
    rw [unit_weighted,unit_mass,List.length_range]
    change reference.2.cap*FiniteHashSums.total (2^width) (fun raw=>if
      WordHashActualCallFamily.hashAt hw limit memory edits (first++word width raw::last) index (word width name)=
      WordHashActualCallFamily.hashAt hw limit memory edits (first++word width raw::last) index (word width query.val) then 1 else 0)≤2*2^width
    rw [hq]
    exact hp
  have hh:=WordHashWordEraseCollision.collision_mean hash (fun _=>1) (List.range (2^width)) names query.val reference.2.cap 2 hcap hn hu
  simpa only [unit_weighted,unit_mass,List.length_range,FiniteHashSums.total,probe,hash] using hh

def workAt {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (world : List (Word width)) (index : Nat) : Nat :=
  (((WordHashActualCallFamily.calls hw limit memory edits world)[index]?).map (fun entry=>WordHashWordBankCalls.work entry.2)).getD 0

def tailProbe {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (world : List (Word width)) (index : Nat) (reference : WordHashWordBankCalls.Call width)
    (records : List (WordHashGlobalBuild.Entry width)) : Nat :=
  ((((WordHashHeapBank.load reference.bank.memory reference.start reference.cap reference.bank.liveCount reference.bank.liveCount).map
    WordHashSlotPayload.payload).map (fun entry=>probe hw limit memory edits world index (WordHashArrayKeys.keys records) entry.1))).getD 0

theorem world_work {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (world : List (Word width)) (hlen : world.length=edits.length+1)
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) (index : Nat) (reference : WordHashWordCallEpochHistory.Entry width)
    (records : List (WordHashGlobalBuild.Entry width)) (he : (refCalls hw limit memory edits)[index]?=some reference)
    (href : WordHashLazyAPI.Rep reference.2.hash reference.2.cap records
      (WordHashHeapPut.view reference.2.start reference.2.cap reference.2.bank)) :
    workAt hw limit memory edits world index≤256+65536*(1+
      probe hw limit memory edits world index (WordHashArrayKeys.keys records) reference.2.key+
      tailProbe hw limit memory edits world index reference.2 records) := by
  cases world with
  | nil => simp only [List.length_nil] at hlen;omega
  | cons initialRaw draws =>
    have hd : draws.length=edits.length:=by simp only [List.length_cons] at hlen;omega
    obtain ⟨a,ha,hepoch,hrel,hwork⟩:=WordHashActualCallFamily.actual_indexed_envelope hw limit memory edits initialRaw (word width 0)
      draws (refDraws edits) hd (by simp only [refDraws,List.length_replicate]) hl hspace index reference records he href
    have hp : ∀ query,probe hw limit memory edits (initialRaw::draws) index (WordHashArrayKeys.keys records) query=
        WordHashWordCollisionWork.collisions a.2.hash records query:=by
      intro query
      simp only [probe,WordHashActualCallFamily.hashAt,ha,Option.map_some,Option.getD_some,
        WordHashWordCollisionWork.collisions]
      rfl
    have ht : tailProbe hw limit memory edits (initialRaw::draws) index reference.2 records=
        WordHashActualCallFamily.tailCollisions reference.2 a.2 records:=by
      unfold tailProbe WordHashActualCallFamily.tailCollisions
      simp only [hp]
    unfold workAt
    rw [ha]
    rw [hp reference.2.key,ht]
    exact hwork

theorem keys_bounded {width : Nat} (records : List (WordHashGlobalBuild.Entry width)) :
    ∀ name∈WordHashArrayKeys.keys records,name<2^width := by
  intro name hn
  simp only [WordHashArrayKeys.keys,WordHashLogicalRecords.logical,List.map_map,Function.comp_def] at hn
  obtain ⟨entry,he,rfl⟩:=List.mem_map.mp hn
  exact entry.1.isLt

theorem prefix_work_mean {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (first last : List (Word width)) (hlength : first.length+last.length=edits.length)
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) (index : Nat) (reference : WordHashWordCallEpochHistory.Entry width)
    (spec : WordHashSeededRequest.Spec width) (he : (refCalls hw limit memory edits)[index]?=some reference)
    (hm : WordHashSeededRequest.Matches spec ⟨reference.2.cap,reference.2.hash⟩) (hc : first.length=reference.1)
    (records : List (WordHashGlobalBuild.Entry width))
    (href : WordHashLazyAPI.Rep reference.2.hash reference.2.cap records
      (WordHashHeapPut.view reference.2.start reference.2.cap reference.2.bank)) :
    FiniteHashSums.total (2^width) (fun raw=>workAt hw limit memory edits (first++word width raw::last) index)≤327936*2^width := by
  have hlen : (WordHashArrayKeys.keys records).length≤reference.2.cap:=by
    have h : records.length≤reference.2.cap:=by rw [←href.model.count_eq];exact href.model.count_le
    simpa only [WordHashArrayKeys.keys,WordHashLogicalRecords.logical,List.length_map] using h
  have hq:=prefix_probe_mean hw limit memory edits first last hlength hl hspace index reference spec he hm hc
    (WordHashArrayKeys.keys records) hlen (keys_bounded records) reference.2.key
  have ht : FiniteHashSums.total (2^width) (fun raw=>tailProbe hw limit memory edits (first++word width raw::last) index reference.2 records)≤2*2^width:=by
    cases hs : WordHashHeapBank.load reference.2.bank.memory reference.2.start reference.2.cap reference.2.bank.liveCount reference.2.bank.liveCount with
    | none =>
      simp only [tailProbe,hs,Option.map_none,Option.getD_none,FiniteHashSums.total_constant,Nat.mul_zero]
      exact Nat.zero_le _
    | some node =>
      simpa only [tailProbe,hs,Option.map_some,Option.getD_some,WordHashSlotPayload.payload] using
        prefix_probe_mean hw limit memory edits first last hlength hl hspace index reference spec he hm hc
          (WordHashArrayKeys.keys records) hlen (keys_bounded records) node.key
  have h:=FiniteHashSums.total_mono (2^width)
    (fun raw=>workAt hw limit memory edits (first++word width raw::last) index)
    (fun raw=>256+65536*(1+probe hw limit memory edits (first++word width raw::last) index (WordHashArrayKeys.keys records) reference.2.key+
      tailProbe hw limit memory edits (first++word width raw::last) index reference.2 records))
    (by
      intro raw hr
      exact world_work hw limit memory edits _
        (by simp only [List.length_append,List.length_cons];omega)
        hl hspace index reference records he href)
  simp only [FiniteHashSums.total_add,FiniteHashSums.total_scale,FiniteHashSums.total_constant,Nat.mul_one] at h
  omega

theorem coordinate_inner (alphabet before after : Nat) (cost : List Nat → Nat) :
    FiniteRawProduct.total alphabet (before+(1+after)) cost=
      FiniteRawProduct.total alphabet before (fun first=>FiniteRawProduct.total alphabet after
        (fun last=>FiniteHashSums.total alphabet (fun selected=>cost (first++selected::last)))) := by
  rw [WordHashActualEpochCoordinates.product_append,Nat.one_add]
  change FiniteRawProduct.total alphabet before (fun first=>FiniteHashSums.total alphabet
    (fun selected=>FiniteRawProduct.total alphabet after (fun last=>cost (first++selected::last))))=_
  apply FiniteRawProduct.congr
  intro first hf
  exact (WordHashActualEpochCoordinates.product_sum_swap alphabet after (fun last selected=>cost (first++selected::last))).symm

theorem product_call_mean {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width)
    (index : Nat) (reference : WordHashWordCallEpochHistory.Entry width) (he : (refCalls hw limit memory edits)[index]?=some reference)
    (records : List (WordHashGlobalBuild.Entry width))
    (href : WordHashLazyAPI.Rep reference.2.hash reference.2.cap records
      (WordHashHeapPut.view reference.2.start reference.2.cap reference.2.bank)) :
    FiniteRawProduct.total (2^width) (edits.length+1)
      (fun world=>workAt hw limit memory edits (world.map (word width)) index)≤(2^width)^(edits.length+1)*327936 := by
  obtain ⟨spec,hcoord,hmatch⟩:=WordHashActualCallFamily.calls_coordinates hw limit memory edits (word width 0) (refDraws edits)
    (by simp only [refDraws,List.length_replicate]) hl hspace reference (List.mem_of_getElem? he)
  have hb:=(List.getElem?_eq_some_iff.mp hcoord).1
  have hep : reference.1≤edits.length:=by
    simp only [List.length_map,List.length_cons,refDraws,List.length_replicate] at hb
    omega
  have hsplit : edits.length+1=reference.1+(1+(edits.length-reference.1)):=by omega
  calc
    _ = FiniteRawProduct.total (2^width) reference.1 (fun first=>FiniteRawProduct.total (2^width) (edits.length-reference.1)
        (fun last=>FiniteHashSums.total (2^width) (fun raw=>workAt hw limit memory edits
          (first.map (word width)++word width raw::last.map (word width)) index))) := by
      rw [hsplit,coordinate_inner]
      simp only [List.map_append,List.map_cons]
    _ ≤ FiniteRawProduct.total (2^width) reference.1 (fun _=>FiniteRawProduct.total (2^width) (edits.length-reference.1)
        (fun _=>327936*2^width)) := by
      apply FiniteRawProduct.mono
      intro first hf
      apply FiniteRawProduct.mono
      intro last hs
      exact prefix_work_mean hw limit memory edits (first.map (word width)) (last.map (word width))
        (by simp only [List.length_map,hf.1,hs.1];omega) hl hspace index reference spec he hmatch
        (by simpa only [List.length_map] using hf.1) records href
    _ = _ := by
      simp only [FiniteRawProduct.constant]
      calc
        _ = (2^width)^(reference.1+(edits.length-reference.1))*(2^width)*327936 := by rw [Nat.pow_add];ac_rfl
        _ = _ := by rw [Nat.add_sub_of_le hep,Nat.pow_succ]

theorem list_index_sum {α : Type} (values : List α) (cost : α → Nat) :
    (values.map cost).sum=FiniteHashSums.total values.length
      (fun index=>(values[index]?.map cost).getD 0) := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_comm tail.length 1,
      FiniteHashSums.total_split]
    simp only [FiniteHashSums.total_succ,FiniteHashSums.total_zero,Nat.zero_add,
      List.getElem?_cons_zero,Option.map_some,Option.getD_some,Nat.one_add,List.getElem?_cons_succ]

theorem product_finite_swap (alphabet draws count : Nat) (cost : List Nat → Nat → Nat) :
    FiniteRawProduct.total alphabet draws (fun world=>FiniteHashSums.total count (cost world))=
      FiniteHashSums.total count (fun index=>FiniteRawProduct.total alphabet draws (fun world=>cost world index)) := by
  induction draws generalizing cost with
  | zero => rfl
  | succ draws ih =>
    change FiniteHashSums.total alphabet (fun head=>FiniteRawProduct.total alphabet draws
      (fun tail=>FiniteHashSums.total count (fun index=>cost (head::tail) index)))=_
    calc
      _ = FiniteHashSums.total alphabet (fun head=>FiniteHashSums.total count
          (fun index=>FiniteRawProduct.total alphabet draws (fun tail=>cost (head::tail) index))) := by
        apply FiniteHashSums.total_congr
        intro head hh
        exact ih (fun tail index=>cost (head::tail) index)
      _ = _ := WordHashActualEpochCoordinates.sum_swap alphabet count
        (fun head index=>FiniteRawProduct.total alphabet draws (fun tail=>cost (head::tail) index))

theorem world_charge_sum {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (world : List (Word width)) (hlen : world.length=edits.length+1)
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    WordHashActualRawLaw.bankCharge hw limit memory edits world=
      FiniteHashSums.total (refCalls hw limit memory edits).length (workAt hw limit memory edits world) := by
  have hn : (WordHashActualCallFamily.calls hw limit memory edits world).length=(refCalls hw limit memory edits).length:=by
    cases world with
    | nil => simp only [List.length_nil] at hlen;omega
    | cons initialRaw draws =>
      have hd : draws.length=edits.length:=by simp only [List.length_cons] at hlen;omega
      exact WordHashActualCallSkeleton.matched_length _ _
        (WordHashActualCallFamily.matched_calls hw limit memory edits initialRaw (word width 0) draws (refDraws edits)
          hd (by simp only [refDraws,List.length_replicate]) hl hspace)
  rw [WordHashActualCallFamily.charge_projection]
  have h:=list_index_sum (WordHashActualCallFamily.calls hw limit memory edits world)
    (fun entry=>WordHashWordBankCalls.work entry.2)
  rw [hn] at h
  exact h

theorem initialized_bank_mean {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    FiniteRawProduct.total (2^width) (edits.length+1)
      (fun world=>WordHashActualRawLaw.bankCharge hw limit memory edits (world.map (word width)))≤
        (2^width)^(edits.length+1)*(3279360*edits.length) := by
  have hc : (refCalls hw limit memory edits).length≤10*edits.length:=
    WordHashActualCallFamily.calls_count hw limit memory edits (word width 0) (refDraws edits)
      (by simp only [refDraws,List.length_replicate]) hl hspace
  calc
    _ = FiniteRawProduct.total (2^width) (edits.length+1) (fun world=>
        FiniteHashSums.total (refCalls hw limit memory edits).length
          (workAt hw limit memory edits (world.map (word width)))) := by
      apply FiniteRawProduct.congr
      intro world hs
      exact world_charge_sum hw limit memory edits _ (by simpa only [List.length_map] using hs.1) hl hspace
    _ = FiniteHashSums.total (refCalls hw limit memory edits).length (fun index=>
        FiniteRawProduct.total (2^width) (edits.length+1)
          (fun world=>workAt hw limit memory edits (world.map (word width)) index)) :=
      product_finite_swap _ _ _ _
    _ ≤ FiniteHashSums.total (refCalls hw limit memory edits).length
        (fun _=>(2^width)^(edits.length+1)*327936) := by
      apply FiniteHashSums.total_mono
      intro index hi
      let reference := (refCalls hw limit memory edits)[index]
      have he : (refCalls hw limit memory edits)[index]?=some reference:=List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩
      obtain ⟨records,href⟩:=WordHashActualCallFamily.reference_records hw limit memory edits (word width 0) (refDraws edits)
        (by simp only [refDraws,List.length_replicate]) hl hspace index reference he
      exact product_call_mean hw limit memory edits hl hspace index reference he records href
    _ ≤ _ := by
      rw [FiniteHashSums.total_constant]
      calc
        _ ≤ (10*edits.length)*((2^width)^(edits.length+1)*327936) := Nat.mul_le_mul_right _ hc
        _ = _ := by
          change (10*edits.length)*((2^width)^(edits.length+1)*327936)=
            (2^width)^(edits.length+1)*((10*327936)*edits.length)
          ac_rfl

theorem initialized_selected_mean {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (scratch : Packet width) (edits : List (Edit width)) (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    FiniteRawProduct.total (2^width) (edits.length+1)
      (fun world=>WordHashActualRawLaw.selectedWork hw limit memory scratch edits (world.map (word width)))≤
        (2^width)^(edits.length+1)*(3288170*edits.length) := by
  have h:=WordHashActualRawLaw.selected_product_bound hw limit memory scratch edits hl hspace
  have hb:=initialized_bank_mean hw limit memory edits hl hspace
  calc
    _ ≤ (2^width)^(edits.length+1)*(8810*edits.length)+
        (2^width)^(edits.length+1)*(3279360*edits.length) :=
      Nat.le_trans h (Nat.add_le_add_left hb _)
    _ = _ := by rw [←Nat.mul_add,←Nat.add_mul]

end DynamicLexBFS.WordHashActualBankMean
