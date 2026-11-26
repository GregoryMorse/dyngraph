module
public import WordHashCapacity

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashBufferFootprint
open WordHashLookupPacket WordHashResizeMode WordHashResizeController WordHashCapacity

def bankWords {width : Nat} (state : WordHashLazyBank.State width) : Nat :=
  state.heads.values.size+state.heads.owners.size+state.heads.directory.size+state.data.size

def words {width : Nat} : Mode width → Nat
  | .single _ _ state => bankWords state
  | .active _ _ _ _ banks => bankWords banks.old+bankWords banks.new

theorem bank_exact {width buckets : Nat} (cap : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : WordHashLazyBank.State width)
    (hr : WordHashLazyAPI.Rep hash cap records state) : bankWords state=3*buckets+4*cap := by
  unfold bankWords
  rw [hr.heads.values_size,hr.heads.owners_size,hr.heads.directory_size,hr.data_size]
  omega

theorem represented_bound {width : Nat} (mode : Mode width) (contents : Nat → Option Nat)
    (hv : Valid mode contents) (hb : Budget mode) : words mode≤64*(live mode+2) := by
  cases mode with
  | single buckets hash state =>
    obtain ⟨cap,records,hr,_⟩:=hv
    have hc:=rep_capacity cap hash records state hr
    have hw:=bank_exact cap hash records state hr
    change buckets=capacity state ∧ capacity state≤4*(state.count.val+2) at hb
    change bankWords state≤64*(state.count.val+2)
    omega
  | active oldBuckets newBuckets oldHash newHash banks =>
    obtain ⟨oldCapacity,newCapacity,old,new,hr,_,_⟩:=hv
    have hco:=rep_capacity oldCapacity oldHash old banks.old hr.1
    have hcn:=rep_capacity newCapacity newHash new banks.new hr.2.1
    have hwo:=bank_exact oldCapacity oldHash old banks.old hr.1
    have hwn:=bank_exact newCapacity newHash new banks.new hr.2.1
    change _ ∧ _ ∧ _ ∧ _ at hb
    change bankWords banks.old+bankWords banks.new≤64*(banks.old.count.val+banks.new.count.val+2)
    omega

theorem history_bound {width : Nat} (mode : Mode width) (contents : Nat → Option Nat)
    (hv : Valid mode contents) (hb : Budget mode) (edits : List (Edit width × Option (Supply width))) :
    words (drive mode edits).1≤64*(live (drive mode edits).1+2) :=
  represented_bound _ _ (history mode contents hv edits).1 (history_budget mode contents hv hb edits)

theorem initial_budget {width : Nat} (hash : Word width → Fin 4)
    (values owners directory data : Array (Word width)) (hd : data.size=16) :
    Budget (.single 4 hash (WordHashLazyBank.start values owners directory data)) := by
  simp only [Budget,capacity,WordHashLazyBank.start,hd,
    word_value width 0 (Nat.two_pow_pos width)]
  decide

theorem initialized_history {width : Nat} (hash : Word width → Fin 4)
    (values owners directory data : Array (Word width))
    (hv : values.size=4) (ho : owners.size=4) (hdir : directory.size=4) (hd : data.size=16)
    (hw : 26<2^width) (edits : List (Edit width × Option (Supply width))) :
    let initial : Mode width:=.single 4 hash (WordHashLazyBank.start values owners directory data)
    let final:=(drive initial edits).1
    Valid final (replay (fun _=>none) edits (drive initial edits).2) ∧
      Budget final ∧ words final≤64*(live final+2) := by
  have hr:=WordHashLazyAPI.initial 4 4 hash values owners directory data hv ho hdir hd
    (by omega) (by omega) (by omega)
  have hvalid : Valid (.single 4 hash (WordHashLazyBank.start values owners directory data)) (fun _=>none) :=
    ⟨4,[],hr,rfl⟩
  have hb:=initial_budget hash values owners directory data hd
  exact ⟨(history _ _ hvalid edits).1,history_budget _ _ hvalid hb edits,history_bound _ _ hvalid hb edits⟩

end DynamicLexBFS.WordHashBufferFootprint
