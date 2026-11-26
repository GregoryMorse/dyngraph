module
public import WordHashArena

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashArenaSupply
open WordHashLookupPacket WordHashResizeMode WordHashResizeController WordHashArena

def slice {width : Nat} (memory : Word width → Word width) (start offset size : Nat) : Array (Word width) :=
  Array.ofFn (fun index : Fin size => memory (word width (start+offset+index.val)))

def raw {width : Nat} (limit : Nat) (memory : Word width → Word width) (slot : Bool)
    (cap : Nat) (hash : Word width → Fin cap) : Supply width :=
  ⟨cap,hash,slice memory (base limit slot) 0 cap,slice memory (base limit slot) cap cap,
    slice memory (base limit slot) (2*cap) cap,slice memory (base limit slot) (3*cap) (4*cap)⟩

def bank {width : Nat} (limit : Nat) (memory : Word width → Word width) (slot : Bool)
    (cap : Nat) (headCount liveCount : Word width) : WordHashLazyBank.State width :=
  ⟨⟨slice memory (base limit slot) 0 cap,slice memory (base limit slot) cap cap,
    slice memory (base limit slot) (2*cap) cap,headCount⟩,
    slice memory (base limit slot) (3*cap) (4*cap),liveCount⟩

theorem raw_sizes {width : Nat} (limit : Nat) (memory : Word width → Word width) (slot : Bool)
    (cap : Nat) (hash : Word width → Fin cap) :
    (raw limit memory slot cap hash).values.size=cap ∧
      (raw limit memory slot cap hash).owners.size=cap ∧
      (raw limit memory slot cap hash).directory.size=cap ∧
      (raw limit memory slot cap hash).data.size=4*cap := by
  simp only [raw,slice,Array.size_ofFn,and_self]

theorem slice_read {width : Nat} (memory : Word width → Word width) (start offset size : Nat)
    (index : Fin size) : (slice memory start offset size)[index.val]'(by simpa only [slice,Array.size_ofFn] using index.isLt)=
      memory (word width (start+offset+index.val)) := by
  simp only [slice,Array.getElem_ofFn]

theorem reserved_address {width : Nat} (limit requested : Nat) (state next : State width) (slot : Bool)
    (hv : WordHashArena.Valid limit state) (hr : reserve limit requested state=some (next,slot))
    (offset index : Nat) (hi : offset+index<7*requested) :
    let pointer:=word width (base limit slot+offset+index)
    pointer.val=base limit slot+offset+index ∧ Owns limit next slot pointer.val := by
  have hc:=reserve_correct limit requested state next slot hv hr
  have ho : Owns limit next slot (base limit slot+offset+index) := by
    unfold Owns
    rw [hc.2.2.2.2.2.1]
    omega
  have hf:=(owned_finite limit next slot _ hc.2.2.2.1 hc.2.2.1 ho).2
  simp only [word_value width _ hf]
  exact ⟨True.intro,ho⟩

theorem reserved_distinct {width : Nat} (limit requested : Nat) (state next : State width) (oldSlot slot : Bool)
    (hv : WordHashArena.Valid limit state) (hr : reserve limit requested state=some (next,slot))
    (hold : 0<(get state oldSlot).val) : oldSlot≠slot := by
  have hc:=reserve_correct limit requested state next slot hv hr
  intro he;subst oldSlot
  have hz:=hc.2.2.2.2.1
  omega

theorem reserved_bank_image {width : Nat} (limit requested : Nat) (state next : State width) (slot oldSlot : Bool)
    (hv : WordHashArena.Valid limit state) (hr : reserve limit requested state=some (next,slot))
    (cap : Nat) (headCount liveCount : Word width) :
    bank limit next.memory oldSlot cap headCount liveCount=bank limit state.memory oldSlot cap headCount liveCount := by
  have hc:=reserve_correct limit requested state next slot hv hr
  rw [hc.2.2.2.2.2.2.2.1]

theorem reserved_initial {width : Nat} (limit requested : Nat) (state next : State width) (slot : Bool)
    (hv : WordHashArena.Valid limit state) (hr : reserve limit requested state=some (next,slot))
    (hash : Word width → Fin requested) :
    WordHashLazyAPI.Rep hash requested []
      (bank limit next.memory slot requested (word width 0) (word width 0)) := by
  have hc:=reserve_correct limit requested state next slot hv hr
  have hs:=raw_sizes limit next.memory slot requested hash
  exact WordHashLazyAPI.initial requested requested hash _ _ _ _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
    (by omega) (by omega) (by omega)

theorem prepared_reservation {width oldBuckets : Nat} (limit requested oldCapacity : Nat)
    (state next : State width) (oldSlot slot : Bool) (oldHash : Word width → Fin oldBuckets)
    (hash : Word width → Fin requested) (old : List (WordHashGlobalBuild.Entry width))
    (source : WordHashLazyBank.State width)
    (hv : WordHashArena.Valid limit state) (hr : reserve limit requested state=some (next,slot))
    (hclaim : (get state oldSlot).val=oldCapacity) (hpositive : 0<oldCapacity)
    (himage : source=bank limit state.memory oldSlot oldCapacity source.heads.count source.count)
    (hrep : WordHashLazyAPI.Rep oldHash oldCapacity old source)
    (hb : WordHashCapacity.Budget (.single oldBuckets oldHash source))
    (selected : WordHashLazySchedule.target source.count.val oldCapacity=some requested) :
    oldSlot≠slot ∧
      source=bank limit next.memory oldSlot oldCapacity source.heads.count source.count ∧
      ∃ prepared,prepare (.single oldBuckets oldHash source) (some (raw limit next.memory slot requested hash))=some prepared ∧
        WordHashResizeMode.Valid prepared (WordHashBoundedMap.view old) ∧ Editable prepared ∧
        WordHashCapacity.Budget prepared ∧ WordHashCapacity.Prepared prepared := by
  have hc:=reserve_correct limit requested state next slot hv hr
  have hs:=raw_sizes limit next.memory slot requested hash
  have hw : 5*(requested+1)+1<2^width := by omega
  have hentry:=WordHashLazySchedule.begin_correct oldCapacity requested oldBuckets oldHash hash old source hrep
    _ _ _ _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hw selected
  have ht : WordHashLazySchedule.target source.count.val (source.data.size/4)=some requested := by
    rw [(WordHashLazyAPI.layout oldCapacity oldHash old source hrep).2.2];exact selected
  let prepared:=normalize (.active oldBuckets requested oldHash hash
    (WordHashLazyMigration.start source (raw limit next.memory slot requested hash).values
      (raw limit next.memory slot requested hash).owners (raw limit next.memory slot requested hash).directory
      (raw limit next.memory slot requested hash).data))
  have hp : prepare (.single oldBuckets oldHash source) (some (raw limit next.memory slot requested hash))=some prepared := by
    have hbuckets : (raw limit next.memory slot requested hash).buckets=requested := rfl
    simp only [prepare,normalize,ht,hbuckets,ite_true,hentry.1]
    rfl
  have hvalid : WordHashResizeMode.Valid (.single oldBuckets oldHash source) (WordHashBoundedMap.view old) :=
    ⟨oldCapacity,old,hrep,rfl⟩
  have hpvalid:=prepare_sound _ _ hvalid _ prepared hp
  have hpbudget:=WordHashCapacity.prepare_budget _ hb _ prepared hp
  refine ⟨reserved_distinct limit requested state next oldSlot slot hv hr (by omega),?_,prepared,hp,
    hpvalid.1,hpvalid.2,hpbudget⟩
  exact himage.trans (reserved_bank_image limit requested state next slot oldSlot hv hr oldCapacity source.heads.count source.count).symm

def store {width : Nat} (state : State width) (pointer value : Word width) : State width :=
  {state with memory:=fun address=>if address=pointer then value else state.memory address}

theorem store_frame {width : Nat} (limit : Nat) (state : State width) (slot other : Bool)
    (pointer query value : Word width) (hv : WordHashArena.Valid limit state) (hne : slot≠other)
    (hp : Owns limit state slot pointer.val) (hq : Owns limit state other query.val) :
    (store state pointer value).memory query=state.memory query := by
  have hneq : query≠pointer := by
    intro he;subst query
    exact owned_disjoint limit state slot other pointer.val hv hne hp hq
  exact ite_eq_right hneq

def retire {width : Nat} (state : State width) (slot : Bool) (sourceCount : Word width) : State width :=
  if sourceCount.val=0 then release state slot else state

theorem retired_normalization {width oldBuckets newBuckets : Nat} (limit : Nat) (state : State width)
    (oldSlot newSlot : Bool) (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (banks : WordHashLazyMigration.Banks width) (hv : WordHashArena.Valid limit state)
    (hne : newSlot≠oldSlot) (hz : banks.old.count.val=0) :
    let after:=retire state oldSlot banks.old.count
    normalize (.active oldBuckets newBuckets oldHash newHash banks)=.single newBuckets newHash banks.new ∧
      WordHashArena.Valid limit after ∧ (get after oldSlot).val=0 ∧ get after newSlot=get state newSlot ∧
      after.memory=state.memory ∧ words after+7*(get state oldSlot).val=words state := by
  have hr:=release_correct limit state oldSlot hv
  simp only [retire,hz,ite_true,normalize]
  exact ⟨True.intro,hr.1,hr.2.1,hr.2.2.1 newSlot hne,hr.2.2.2⟩

theorem retirement_image {width : Nat} (limit : Nat) (state : State width) (oldSlot newSlot : Bool)
    (sourceCount : Word width) (hv : WordHashArena.Valid limit state) (hz : sourceCount.val=0)
    (cap : Nat) (headCount liveCount : Word width) :
    bank limit (retire state oldSlot sourceCount).memory newSlot cap headCount liveCount=
      bank limit state.memory newSlot cap headCount liveCount := by
  have hr:=release_correct limit state oldSlot hv
  simp only [retire,hz,ite_true,hr.2.2.2.1]

end DynamicLexBFS.WordHashArenaSupply
