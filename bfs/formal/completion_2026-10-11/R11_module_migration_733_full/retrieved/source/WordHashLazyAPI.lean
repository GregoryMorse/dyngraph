module
public import WordHashLazyErase
public import WordHashBoundedMap

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLazyAPI
open WordHashLookupPacket
open WordHashLazyBank (State project)
open WordHashBoundedMap (view putRecords)

structure Rep {width buckets : Nat} (hash : Word width → Fin buckets) (capacity : Nat)
    (records : List (WordHashGlobalBuild.Entry width)) (state : State width) : Prop where
  width_bound : 18<2^width
  capacity_bound : 5*(capacity+1)+1<2^width
  heads : WordHashLazyHeads.Shape buckets state.heads
  data_size : state.data.size=4*capacity
  model : WordHashGlobalBuild.Model hash capacity records (project buckets state)
  keys : WordHashArrayKeys.Model (project buckets state) (WordHashArrayKeys.keys records)
  nodup : (WordHashArrayKeys.keys records).Nodup

def answer {width buckets : Nat} (state : State width) (hash : Word width → Fin buckets)
    (key : Word width) : Option Nat := (decode (WordHashLazyBank.lookup state hash key)).answer

def put {width buckets : Nat} (state : State width) (hash : Word width → Fin buckets)
    (key value : Word width) : Option (State width) :=
  match answer state hash key with
  | some _ => some (WordHashLazyOverwrite.overwrite state hash key value)
  | none => if state.count.val<state.data.size/4 then some (WordHashLazyInsert.add hash state (key,value)) else none

theorem initial {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (values owners directory data : Array (Word width))
    (hv : values.size=buckets) (ho : owners.size=buckets) (hdir : directory.size=buckets)
    (hd : data.size=4*capacity) (hb : buckets<2^width)
    (hw : 18<2^width) (hp : 5*(capacity+1)+1<2^width) :
    Rep hash capacity [] (WordHashLazyBank.start values owners directory data) := by
  have hm:=WordHashLazyBank.start_model capacity buckets hash values owners directory data hd
  have hnone : ∀ index : Nat,((project buckets (WordHashLazyBank.start values owners directory data)).data[index]?).getD none=none := by
    intro index
    exact hm.unused index (by change (word width 0).val≤index;rw [word_value width 0 (Nat.two_pow_pos width)];omega)
  refine ⟨hw,hp,WordHashLazyHeads.initialize_shape buckets values owners directory hv ho hdir hb,hd,hm,?_,List.nodup_nil⟩
  constructor
  · intro index record hr;rw [hnone] at hr;cases hr
  · intro first second left right hl _ _;rw [hnone] at hl;cases hl

theorem query {width buckets : Nat} (capacity : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : State width)
    (hr : Rep hash capacity records state) (key : Word width) :
    answer state hash key=view records key.val :=
  (WordHashLazyBank.query_correct capacity buckets state hash records hr.model hr.data_size key hr.width_bound hr.capacity_bound).1

theorem layout {width buckets : Nat} (capacity : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : State width)
    (hr : Rep hash capacity records state) :
    state.count.val=records.length ∧ state.count.val≤capacity ∧ state.data.size/4=capacity := by
  refine ⟨hr.model.count_eq,hr.model.count_le,?_⟩
  rw [hr.data_size,Nat.mul_div_cancel_left _ (by decide : 0<4)]

theorem put_correct {width buckets : Nat} (capacity : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : State width)
    (hr : Rep hash capacity records state) (key value : Word width)
    (ha : view records key.val≠none ∨ records.length<capacity) :
    ∃ changed,put state hash key value=some changed ∧
      Rep hash capacity (putRecords records key value) changed ∧
      view (putRecords records key value)=CertificateCellMap.put (view records) key.val (some value.val) := by
  have hquery:=query capacity hash records state hr key
  have hl:=layout capacity hash records state hr
  have heffect : view (putRecords records key value)=CertificateCellMap.put (view records) key.val (some value.val) := by
    funext query;exact WordHashBoundedMap.put_effect width records key value query
  cases hb : view records key.val with
  | none =>
    have hlen : records.length<capacity := by rcases ha with ha | ha;exact False.elim (ha hb);exact ha
    have hroom : state.count.val<capacity := by rw [hl.1];exact hlen
    have hf : key.val∉WordHashArrayKeys.keys records := WordHashTypedValue.lookup_none (WordHashLogicalRecords.logical records) key.val hb
    refine ⟨WordHashLazyInsert.add hash state (key,value),?_,?_,heffect⟩
    · simp only [put,hquery,hb,hl.2.2,hroom,ite_true]
    · simp only [putRecords,hb]
      exact ⟨hr.width_bound,hr.capacity_bound,WordHashLazyInsert.add_shape buckets hash state (key,value) hr.heads,
        (WordHashLazyInsert.add_layout capacity buckets hash state (key,value) hroom (by have h:=hr.capacity_bound;omega)).1.trans hr.data_size,
        WordHashLazyInsert.add_model capacity buckets hash records state (key,value) hr.heads hr.model hr.data_size hroom
          (by have h:=hr.capacity_bound;omega) (by have h:=hr.width_bound;omega),
        WordHashLazyInsert.add_keys capacity buckets hash records state (key,value) hr.heads hr.keys hf hr.data_size hroom
          (by have h:=hr.capacity_bound;omega) (by have h:=hr.width_bound;omega),
        List.nodup_cons.mpr ⟨hf,hr.nodup⟩⟩
  | some previous =>
    have hnew:=WordHashLazyOverwrite.correct capacity buckets state hash records hr.model hr.keys hr.data_size key value hr.width_bound hr.capacity_bound
    refine ⟨WordHashLazyOverwrite.overwrite state hash key value,?_,?_,heffect⟩
    · simp only [put,hquery,hb]
    · simp only [putRecords,hb]
      exact ⟨hr.width_bound,hr.capacity_bound,WordHashLazyOverwrite.head_shape buckets state hash key value hr.heads,
        (WordHashLazyOverwrite.metadata state hash key value).2.2.trans hr.data_size,hnew.1,hnew.2,
        by rw [WordHashTypedValue.keys];exact hr.nodup⟩

theorem full {width buckets : Nat} (capacity : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : State width)
    (hr : Rep hash capacity records state) (key value : Word width)
    (hm : view records key.val=none) (hf : records.length=capacity) : put state hash key value=none := by
  have hl:=layout capacity hash records state hr
  simp only [put,query capacity hash records state hr key,hm,hl.1,hf,hl.2.2,Nat.lt_irrefl,ite_false]

theorem erase_correct {width buckets : Nat} (capacity : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : State width)
    (hr : Rep hash capacity records state) (key : Word width) :
    ∃ changed,Rep hash capacity changed (WordHashLazyErase.erase state hash key) ∧
      view changed=CertificateCellMap.put (view records) key.val none := by
  obtain ⟨changed,hm,hk,hn,he⟩:=WordHashLazyErase.correct capacity buckets state hash records hr.heads hr.model hr.nodup hr.keys
    hr.data_size key hr.width_bound hr.capacity_bound
  have hmeta:=WordHashLazyErase.metadata buckets state hash key hr.heads
  refine ⟨changed,⟨hr.width_bound,hr.capacity_bound,hmeta.2.2,hmeta.1.trans hr.data_size,hm,hk,hn⟩,?_⟩
  funext query;exact he query

theorem erase_hit_count {width buckets : Nat} (capacity : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : State width)
    (hr : Rep hash capacity records state) (key : Word width) (ha : view records key.val≠none) :
    (WordHashLazyErase.erase state hash key).count.val+1=state.count.val := by
  have htag : (WordHashLazyBank.lookup state hash key).answerTag.val≠0 := by
    intro hz
    have hq:=query capacity hash records state hr key
    simp only [answer,decode,hz,ite_true] at hq
    exact ha hq.symm
  have hh : WordHashLazyErase.hit state hash key=some ((WordHashLazyBank.lookup state hash key).cursor.val-1) := by
    simp only [WordHashLazyErase.hit,htag,ite_false]
  let slot:=(WordHashLazyBank.lookup state hash key).cursor.val-1
  have hv:=WordHashLazyErase.hit_valid capacity buckets state hash records hr.model hr.data_size key hr.width_bound hr.capacity_bound
  have hvalid : ∃ victim,((project buckets state).data[slot]?).getD none=some victim ∧ victim.key.val=key.val := by
    simpa only [hh,WordHashDenseCompact.ValidHit] using hv
  obtain ⟨victim,hvictim,_⟩:=hvalid
  have hslot : slot<state.count.val := WordHashValueInvariant.slot_lt_count width capacity buckets hash records _ hr.model slot victim hvictim
  have hpos : 0<state.count.val := by omega
  obtain ⟨last,hlast⟩:=WordHashDenseOccupancy.last width capacity buckets hash records _ hr.model hr.nodup hpos
  have hload : WordHashLazyBank.load state state.count=some last := by
    rw [WordHashLazyBank.load_refinement buckets state]
    simp only [WordHashLookupArray.read,show state.count.val≠0 by omega,ite_false]
    exact hlast
  simp only [WordHashLazyErase.erase,hh,hload]
  by_cases he : slot=state.count.val-1
  · rw [ite_eq_left he]
    change (word width (state.count.val-1)).val+1=state.count.val
    rw [word_value width _ (by have h:=state.count.isLt;omega)];omega
  · rw [ite_eq_right he]
    rw [(WordHashLazyRelocate.layout buckets hash state key (word width slot) last hr.heads).1]
    omega

theorem erase_reinsert {width buckets : Nat} (capacity : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : State width)
    (hr : Rep hash capacity records state) (key value : Word width) (ha : view records key.val≠none) :
    ∃ erased changed,Rep hash capacity erased (WordHashLazyErase.erase state hash key) ∧
      put (WordHashLazyErase.erase state hash key) hash key value=some changed ∧
      Rep hash capacity (putRecords erased key value) changed ∧
      view (putRecords erased key value)=CertificateCellMap.put (view records) key.val (some value.val) := by
  obtain ⟨erased,he,heffect⟩:=erase_correct capacity hash records state hr key
  have hcount:=erase_hit_count capacity hash records state hr key ha
  have hroom : erased.length<capacity := by
    have hnew:=(layout capacity hash erased _ he).1
    have hold : state.count.val≤capacity := hr.model.count_le
    omega
  obtain ⟨changed,hput,hrep,hmap⟩:=put_correct capacity hash erased _ he key value (Or.inr hroom)
  refine ⟨erased,changed,he,hput,hrep,?_⟩
  rw [hmap,heffect]
  funext query
  by_cases hq : query=key.val <;> simp only [CertificateCellMap.put,hq,ite_true,ite_false]

theorem put_output {width buckets : Nat} (capacity : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state changed : State width)
    (hr : Rep hash capacity records state) (key value : Word width)
    (hs : put state hash key value=some changed) :
    Rep hash capacity (putRecords records key value) changed ∧
      view (putRecords records key value)=CertificateCellMap.put (view records) key.val (some value.val) := by
  have ha : view records key.val≠none ∨ records.length<capacity := by
    by_cases hm : view records key.val=none
    · apply Or.inr
      by_cases hl : records.length<capacity
      · exact hl
      · have hf : records.length=capacity := by
          have h : state.count.val≤capacity := hr.model.count_le
          have he : state.count.val=records.length := hr.model.count_eq
          omega
        rw [full capacity hash records state hr key value hm hf] at hs;cases hs
    · exact Or.inl hm
  obtain ⟨out,hout,hrep,hmap⟩:=put_correct capacity hash records state hr key value ha
  have he:=Option.some.inj (hout.symm.trans hs)
  exact ⟨he ▸ hrep,hmap⟩

inductive Action (width : Nat) where
  | write (key value : Word width)
  | erase (key : Word width)
  | read (key : Word width)

def run {width buckets : Nat} (hash : Word width → Fin buckets) (state : State width) :
    List (Action width) → Option (State width × List (Option Nat))
  | [] => some (state,[])
  | .write key value::rest =>
    match put state hash key value with
    | none => none
    | some next => match run hash next rest with
      | none => none
      | some result => some (result.1,none::result.2)
  | .erase key::rest =>
    match run hash (WordHashLazyErase.erase state hash key) rest with
    | none => none
    | some result => some (result.1,none::result.2)
  | .read key::rest =>
    let reply:=answer state hash key
    match run hash state rest with
    | none => none
    | some result => some (result.1,reply::result.2)

def replay {width : Nat} (contents : Nat → Option Nat) :
    List (Action width) → (Nat → Option Nat) × List (Option Nat)
  | [] => (contents,[])
  | .write key value::rest =>
    let result:=replay (CertificateCellMap.put contents key.val (some value.val)) rest
    (result.1,none::result.2)
  | .erase key::rest =>
    let result:=replay (CertificateCellMap.put contents key.val none) rest
    (result.1,none::result.2)
  | .read key::rest =>
    let result:=replay contents rest
    (result.1,contents key.val::result.2)

theorem history {width buckets : Nat} (capacity : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : State width)
    (hr : Rep hash capacity records state) (actions : List (Action width))
    (result : State width × List (Option Nat)) (hs : run hash state actions=some result) :
    ∃ changed,Rep hash capacity changed result.1 ∧ view changed=(replay (view records) actions).1 ∧
      result.2=(replay (view records) actions).2 := by
  induction actions generalizing records state result with
  | nil =>
    have he:=Option.some.inj hs
    subst result
    exact ⟨records,hr,rfl,rfl⟩
  | cons action rest ih =>
    cases action with
    | write key value =>
      cases hp : put state hash key value with
      | none => simp only [run,hp] at hs;cases hs
      | some next =>
        have hrep:=put_output capacity hash records state next hr key value hp
        cases ht : run hash next rest with
        | none => simp only [run,hp,ht] at hs;cases hs
        | some out =>
          simp only [run,hp,ht] at hs
          have he:=Option.some.inj hs;subst result
          obtain ⟨changed,hchanged,hmap,hreplies⟩:=ih (putRecords records key value) next hrep.1 out ht
          rw [hrep.2] at hmap hreplies
          exact ⟨changed,hchanged,hmap,congrArg (List.cons none) hreplies⟩
    | erase key =>
      obtain ⟨erased,hrep,heffect⟩:=erase_correct capacity hash records state hr key
      cases ht : run hash (WordHashLazyErase.erase state hash key) rest with
      | none => simp only [run,ht] at hs;cases hs
      | some out =>
        simp only [run,ht] at hs
        have he:=Option.some.inj hs;subst result
        obtain ⟨changed,hchanged,hmap,hreplies⟩:=ih erased _ hrep out ht
        rw [heffect] at hmap hreplies
        exact ⟨changed,hchanged,hmap,congrArg (List.cons none) hreplies⟩
    | read key =>
      cases ht : run hash state rest with
      | none => simp only [run,ht] at hs;cases hs
      | some out =>
        simp only [run,ht] at hs
        have he:=Option.some.inj hs;subst result
        obtain ⟨changed,hchanged,hmap,hreplies⟩:=ih records state hr out ht
        refine ⟨changed,hchanged,hmap,?_⟩
        rw [query capacity hash records state hr key,hreplies]
        rfl

end DynamicLexBFS.WordHashLazyAPI
