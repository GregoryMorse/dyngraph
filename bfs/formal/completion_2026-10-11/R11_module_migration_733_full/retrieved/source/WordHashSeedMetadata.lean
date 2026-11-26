module
public import WordHashSeededHistory

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashSeedMetadata
open WordHashLookupPacket WordHashWordProgram WordHashArenaMode WordHashMultiplyShift
open WordHashResizeMode (Edit)

def sample {width : Nat} (hw : 0<width) (raw : Word width) : Seed width :=
  ⟨raw.val/2,by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
    have hp:=power_split width 1 (by omega)
    simp only [Nat.pow_one] at hp
    have hr:=raw.isLt
    omega⟩

theorem sample_value {width : Nat} (hw : 0<width) (raw : Word width) : (sample hw raw).val=raw.val/2 := rfl

theorem total_double_half (count : Nat) (cost : Nat → Nat) :
    FiniteHashSums.total (2*count) (fun raw=>cost (raw/2))=2*FiniteHashSums.total count cost := by
  induction count with
  | zero => simp only [Nat.mul_zero,FiniteHashSums.total_zero]
  | succ count ih =>
    have he : 2*(count+1)=(2*count+1)+1:=by omega
    rw [he,FiniteHashSums.total_succ,FiniteHashSums.total_succ,ih,FiniteHashSums.total_succ]
    have ha : (2*count)/2=count:=by omega
    have hb : (2*count+1)/2=count:=by omega
    rw [ha,hb]
    omega

theorem raw_seed_uniform (width : Nat) (hw : 0<width) (cost : Nat → Nat) :
    FiniteHashSums.total (2^width) (fun raw=>cost (raw/2))=2*FiniteHashSums.total (2^(width-1)) cost := by
  have hp:=power_split width 1 (by omega)
  simp only [Nat.pow_one] at hp
  rw [←hp]
  exact total_double_half (2^(width-1)) cost

structure Params (width : Nat) where
  bits : Word width
  salt : Word width

abbrev Metadata (width : Nat) := Bool → Params width

def params {width : Nat} (hw : 0<width) (bits : Nat) (seed : Seed width) : Params width :=
  ⟨word width bits,multiplier hw seed⟩

def DescriptorRep {width : Nat} (metadata : Params width) (cap : Nat) (hash : Word width → Fin cap) : Prop :=
  2≤metadata.bits.val ∧ metadata.bits.val<width ∧ metadata.salt.val%2=1 ∧ cap=2^metadata.bits.val ∧
    ∀ key,(hash key).val=(metadata.salt.val*key.val%(2^width))/(2^(width-metadata.bits.val))

def Rep {width : Nat} (state : State width) (metadata : Metadata width) : Prop :=
  match state.layout with
  | .single cap bucketHash slot => DescriptorRep (metadata slot) cap bucketHash
  | .active oc nc oh nh os ns => DescriptorRep (metadata os) oc oh ∧ DescriptorRep (metadata ns) nc nh

theorem params_rep {width : Nat} (hw : 0<width) (bits : Nat) (seed : Seed width) (hg : 2≤bits ∧ bits<width) :
    DescriptorRep (params hw bits seed) (2^bits) (hash bits hw (Nat.le_of_lt hg.2) seed) := by
  have hwidth : width<2^width:=Nat.lt_two_pow_self
  have hb:=word_value width bits (Nat.lt_trans hg.2 hwidth)
  unfold DescriptorRep params
  dsimp only
  rw [hb]
  exact ⟨hg.1,hg.2,multiplier_odd hw seed,rfl,fun _=>rfl⟩

theorem same_layout_rep {width : Nat} (state next : State width) (metadata : Metadata width)
    (hr : Rep state metadata) (he : next.layout=state.layout) : Rep next metadata := by
  unfold Rep
  rw [he]
  exact hr

theorem normalize_rep {width : Nat} (state : State width) (metadata : Metadata width) (hr : Rep state metadata) :
    Rep (normalize state) metadata := by
  cases hl : state.layout with
  | single cap hash slot => simpa only [normalize,hl] using hr
  | active oc nc oh nh os ns =>
    have hh : DescriptorRep (metadata os) oc oh ∧ DescriptorRep (metadata ns) nc nh:=by simpa only [Rep,hl] using hr
    by_cases hz : state.count.val=0
    · simpa only [normalize,hl,hz,ite_true,Rep] using hh.2
    · simpa only [normalize,hl,hz,ite_false] using hr

theorem core_rep {width : Nat} (limit : Nat) (state : State width) (metadata : Metadata width) (edit : Edit width)
    (hr : Rep state metadata) : Rep (WordHashArenaCore.core limit state edit).2.1 metadata := by
  have hn:=normalize_rep state metadata hr
  unfold WordHashArenaCore.core
  dsimp only
  generalize he : normalize state=current at hn ⊢
  cases hl : current.layout with
  | single cap hash slot =>
    cases edit with
    | put key value =>
      simp only []
      split
      · exact hn
      · exact same_layout_rep current _ metadata hn rfl
    | erase key => exact same_layout_rep current _ metadata hn rfl
  | active oc nc oh nh os ns =>
    cases edit with
    | put key value =>
      apply normalize_rep
      exact same_layout_rep current _ metadata hn rfl
    | erase key =>
      apply normalize_rep
      exact same_layout_rep current _ metadata hn rfl

def initialMeta {width : Nat} (hw : 0<width) (seed : Seed width) : Metadata width :=
  fun _=>params hw 2 seed

theorem initial_descriptor {width : Nat} (hw : 0<width) (seed : Seed width) (hg : 2<width) :
    DescriptorRep (params hw 2 seed) 4 (WordHashSeededRequest.initialHash seed) := by
  rw [WordHashSeededRequest.initialHash,dite_eq_left hg]
  exact params_rep hw 2 seed ⟨by decide,hg⟩

theorem initial_rep {width : Nat} (limit : Nat) (hw : 0<width) (memory : Word width → Word width) (seed : Seed width)
    (state : State width) (hg : 2<width)
    (hi : WordHashArenaInitialized.initial limit memory (WordHashSeededRequest.initialHash seed)=some state) :
    Rep state (initialMeta hw seed) := by
  unfold WordHashArenaInitialized.initial at hi
  cases hr : WordHashArena.reserve limit 4 (WordHashArenaInitialized.blank memory) with
  | none => rw [hr] at hi;cases hi
  | some value =>
    rcases value with ⟨arena,slot⟩
    rw [hr] at hi
    have he:=Option.some.inj hi
    rw [←he]
    exact initial_descriptor hw seed hg

def write {width : Nat} (metadata : Metadata width) (lane : Bool) (next : Params width) : Metadata width :=
  fun slot=>if slot=lane then next else metadata slot

theorem enter_rep {width : Nat} (state : State width) (metadata : Metadata width)
    (cap : Nat) (hash : Word width → Fin cap) (slot newSlot : Bool) (request : WordHashArenaEntry.Request width)
    (arena : WordHashArena.State width) (next : Params width)
    (hl : state.layout=.single cap hash slot) (hr : Rep state metadata)
    (hn : DescriptorRep next request.cap request.hash) (hne : slot≠newSlot) :
    Rep (WordHashArenaEntry.enter state cap hash slot request arena newSlot) (write metadata newSlot next) := by
  have hold : DescriptorRep (metadata slot) cap hash:=by simpa only [Rep,hl] using hr
  simp only [Rep,WordHashArenaEntry.enter,write,hne,ite_false,ite_true]
  exact ⟨hold,hn⟩

end DynamicLexBFS.WordHashSeedMetadata
