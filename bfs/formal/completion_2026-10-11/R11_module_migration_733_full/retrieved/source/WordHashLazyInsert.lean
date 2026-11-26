module
public import WordHashLazyBank

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLazyInsert
open WordHashLookupPacket
open WordHashLazyBank (State project)

def setHead {width buckets : Nat} (state : State width) (index : Fin buckets)
    (value : Word width) : State width :=
  {state with heads := WordHashLazyHeads.write state.heads (word width index.val) value}

theorem head_projection {width : Nat} (buckets : Nat) (state : State width)
    (hs : WordHashLazyHeads.Shape buckets state.heads) (index : Fin buckets) (value : Word width) :
    (project buckets (setHead state index value)).heads =
      (project buckets state).heads.setIfInBounds index.val value := by
  have hkey : (word width index.val).val=index.val := word_value width _ (by have h:=hs.word_bound;omega)
  have hsize : (project buckets state).heads.size=buckets := by simp only [project,Array.size_ofFn]
  apply Array.ext
  · simp only [project,Array.size_ofFn,Array.size_setIfInBounds]
  · intro query hl hr
    have hq : query<buckets := by rw [Array.size_setIfInBounds,hsize] at hr;exact hr
    have hwq : (word width query).val=query := word_value width _ (by have h:=hs.word_bound;omega)
    have heq : word width query=word width index.val ↔ query=index.val := by
      constructor
      · intro he;have hv:=congrArg Fin.val he;simpa only [hwq,hkey] using hv
      · intro he;rw [he]
    have hread:=WordHashLazyHeads.write_read buckets state.heads hs (word width index.val) value (word width query)
      (by rw [hkey];exact index.isLt)
    have hleft : ((project buckets (setHead state index value)).heads[query]?).getD (word width 0) =
        if query=index.val then value else WordHashLazyHeads.read state.heads (word width query) := by
      simpa only [project,setHead,Array.getElem?_ofFn,hq,dite_true,Option.getD_some,heq] using hread
    have hright := WordHashLazyHeads.cell_write (project buckets state).heads index.val query value
      (by rw [hsize];exact index.isLt)
    change (((project buckets state).heads.setIfInBounds index.val value)[query]?).getD (word width 0) = _ at hright
    have hold : WordHashLazyHeads.cell (project buckets state).heads query =
        WordHashLazyHeads.read state.heads (word width query) := by
      simp only [WordHashLazyHeads.cell,project,Array.getElem?_ofFn,hq,dite_true,Option.getD_some]
    rw [hold] at hright
    have hc:=hleft.trans hright.symm
    simpa only [Array.getElem?_eq_getElem hl,Array.getElem?_eq_getElem hr,Option.getD_some] using hc

def add {width buckets : Nat} (hash : Word width → Fin buckets) (state : State width)
    (entry : WordHashGlobalBuild.Entry width) : State width :=
  let node : WordHashLookupPacketExec.Record width :=
    ⟨entry.1,entry.2,WordHashLazyHeads.read state.heads (word width (hash entry.1).val)⟩
  setHead (WordHashLazyBank.append state node) (hash entry.1) (word width (state.count.val+1))

theorem add_refinement {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (entry : WordHashGlobalBuild.Entry width)
    (hs : WordHashLazyHeads.Shape buckets state.heads)
    (hd : state.data.size=4*capacity) (hi : state.count.val<capacity)
    (hw : 4*capacity<2^width) (hone : 1<2^width) :
    project buckets (add hash state entry) = WordHashGlobalBuild.add hash (project buckets state) entry := by
  let node : WordHashLookupPacketExec.Record width :=
    ⟨entry.1,entry.2,WordHashLazyHeads.read state.heads (word width (hash entry.1).val)⟩
  have hh := head_projection buckets (WordHashLazyBank.append state node) hs (hash entry.1) (word width (state.count.val+1))
  have hdata := WordHashLazyBank.append_data capacity buckets state node hd hi hw hone
  have hc : (word width (state.count.val+1)).val=state.count.val+1 := word_value width _ (by omega)
  have hheads : (project buckets (add hash state entry)).heads =
      (project buckets state).heads.setIfInBounds (hash entry.1).val (word width ((project buckets state).count+1)) := hh
  have hrecords : (project buckets (add hash state entry)).data =
      (project buckets state).data.setIfInBounds (project buckets state).count
        (some ⟨entry.1,entry.2,WordHashGlobalBuild.head (project buckets state) (hash entry.1)⟩) := by
    rw [WordHashLazyBank.project_head]
    exact hdata
  have hcounter : (project buckets (add hash state entry)).count=(project buckets state).count+1 := hc
  change WordHashGlobalBuild.State.mk (project buckets (add hash state entry)).heads
    (project buckets (add hash state entry)).data (project buckets (add hash state entry)).count = _
  rw [hheads,hrecords,hcounter]
  rfl

theorem add_shape {width : Nat} (buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (entry : WordHashGlobalBuild.Entry width)
    (hs : WordHashLazyHeads.Shape buckets state.heads) :
    WordHashLazyHeads.Shape buckets (add hash state entry).heads := by
  exact WordHashLazyHeads.write_shape buckets state.heads hs _ _
    (by rw [word_value width _ (by have h:=hs.word_bound;have hi:=(hash entry.1).isLt;omega)];exact (hash entry.1).isLt)

theorem add_model {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : State width)
    (entry : WordHashGlobalBuild.Entry width)
    (hs : WordHashLazyHeads.Shape buckets state.heads)
    (hm : WordHashGlobalBuild.Model hash capacity records (project buckets state))
    (hd : state.data.size=4*capacity) (hi : state.count.val<capacity)
    (hw : 4*capacity<2^width) (hone : 1<2^width) :
    WordHashGlobalBuild.Model hash capacity (entry::records) (project buckets (add hash state entry)) := by
  rw [add_refinement capacity buckets hash state entry hs hd hi hw hone]
  exact WordHashGlobalBuild.add_model width buckets hash capacity records _ entry hm hi (by omega)

theorem add_queries {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : State width)
    (entry : WordHashGlobalBuild.Entry width) (key : Word width)
    (hs : WordHashLazyHeads.Shape buckets state.heads)
    (hm : WordHashGlobalBuild.Model hash capacity records (project buckets state))
    (hd : state.data.size=4*capacity) (hi : state.count.val<capacity)
    (hw : 18<2^width) (hp : 5*(capacity+1)+1<2^width) :
    (decode (WordHashLazyBank.lookup (add hash state entry) hash key)).answer=
        WordHashBucketLookup.lookup (WordHashLogicalRecords.logical (entry::records)) key.val ∧
      (decode (WordHashLazyBank.lookup (add hash state entry) hash key)).pc=.done := by
  have hnew:=add_model capacity buckets hash records state entry hs hm hd hi (by omega) (by omega)
  have hdata : (add hash state entry).data.size=4*capacity := by
    simp only [add,setHead,WordHashLazyBank.append,
      WordHashLazyBank.packed_write_raw capacity state.data state.count _ hi (by omega : 4*capacity<2^width),
      WordHashPackedWrite.size,hd]
  exact WordHashLazyBank.query_correct capacity buckets _ hash _ hnew hdata key hw hp

theorem add_keys {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : State width)
    (entry : WordHashGlobalBuild.Entry width)
    (hs : WordHashLazyHeads.Shape buckets state.heads)
    (hk : WordHashArrayKeys.Model (project buckets state) (WordHashArrayKeys.keys records))
    (hf : entry.1.val ∉ WordHashArrayKeys.keys records)
    (hd : state.data.size=4*capacity) (hi : state.count.val<capacity)
    (hw : 4*capacity<2^width) (hone : 1<2^width) :
    WordHashArrayKeys.Model (project buckets (add hash state entry)) (WordHashArrayKeys.keys (entry::records)) := by
  rw [add_refinement capacity buckets hash state entry hs hd hi hw hone]
  have hcap : (project buckets state).data.size=capacity := by
    simp only [project,Array.size_ofFn,hd,Nat.mul_div_cancel_left _ (by decide : 0<4)]
  exact WordHashArrayKeys.add_model width buckets hash _ entry _ hk (by change state.count.val<_ ;rw [hcap];exact hi) hf

theorem add_layout {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (entry : WordHashGlobalBuild.Entry width)
    (hi : state.count.val<capacity) (hw : 4*capacity<2^width) :
    (add hash state entry).data.size=state.data.size ∧
      (add hash state entry).count.val=state.count.val+1 := by
  constructor
  · simp only [add,setHead,WordHashLazyBank.append,
      WordHashLazyBank.packed_write_raw capacity state.data state.count _ hi hw,WordHashPackedWrite.size]
  · exact word_value width _ (by omega)

def build {width buckets : Nat} (hash : Word width → Fin buckets) :
    List (WordHashGlobalBuild.Entry width) → State width → State width
  | [],state => state
  | entry::rest,state => build hash rest (add hash state entry)

theorem build_model {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (edits records : List (WordHashGlobalBuild.Entry width)) (state : State width)
    (hs : WordHashLazyHeads.Shape buckets state.heads)
    (hm : WordHashGlobalBuild.Model hash capacity records (project buckets state))
    (hd : state.data.size=4*capacity) (hi : state.count.val+edits.length≤capacity)
    (hw : 4*capacity<2^width) (hone : 1<2^width) :
    WordHashLazyHeads.Shape buckets (build hash edits state).heads ∧
      (build hash edits state).data.size=4*capacity ∧
      WordHashGlobalBuild.Model hash capacity (edits.reverse++records) (project buckets (build hash edits state)) := by
  induction edits generalizing records state with
  | nil => simpa only [build,List.reverse_nil,List.nil_append] using And.intro hs (And.intro hd hm)
  | cons entry rest ih =>
    have hroom : state.count.val<capacity := by simp only [List.length_cons] at hi;omega
    have hl:=add_layout capacity buckets hash state entry hroom hw
    have hnext:=add_model capacity buckets hash records state entry hs hm hd hroom hw hone
    have htail : (add hash state entry).count.val+rest.length≤capacity := by
      rw [hl.2];simp only [List.length_cons] at hi;omega
    have hout:=ih (entry::records) (add hash state entry) (add_shape buckets hash state entry hs)
      hnext (hl.1.trans hd) htail
    simpa only [build,List.reverse_cons,List.append_assoc,List.singleton_append] using hout

theorem initialized_build {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (values owners directory data : Array (Word width)) (edits : List (WordHashGlobalBuild.Entry width))
    (hv : values.size=buckets) (ho : owners.size=buckets) (hdir : directory.size=buckets)
    (hd : data.size=4*capacity) (hb : buckets<2^width) (hi : edits.length≤capacity)
    (hw : 4*capacity<2^width) (hone : 1<2^width) :
    WordHashLazyHeads.Shape buckets (build hash edits (WordHashLazyBank.start values owners directory data)).heads ∧
      (build hash edits (WordHashLazyBank.start values owners directory data)).data.size=4*capacity ∧
      WordHashGlobalBuild.Model hash capacity edits.reverse
        (project buckets (build hash edits (WordHashLazyBank.start values owners directory data))) := by
  have h:=build_model capacity buckets hash edits [] (WordHashLazyBank.start values owners directory data)
    (WordHashLazyHeads.initialize_shape buckets values owners directory hv ho hdir hb)
    (WordHashLazyBank.start_model capacity buckets hash values owners directory data hd) hd
    (by simpa only [WordHashLazyBank.start,word_value width 0 (Nat.two_pow_pos width),Nat.zero_add] using hi)
    hw hone
  simpa only [List.append_nil] using h

theorem initialized_queries {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (values owners directory data : Array (Word width)) (edits : List (WordHashGlobalBuild.Entry width))
    (hv : values.size=buckets) (ho : owners.size=buckets) (hdir : directory.size=buckets)
    (hd : data.size=4*capacity) (hb : buckets<2^width) (hi : edits.length≤capacity)
    (hw : 18<2^width) (hp : 5*(capacity+1)+1<2^width) (key : Word width) :
    let final := build hash edits (WordHashLazyBank.start values owners directory data)
    (decode (WordHashLazyBank.lookup final hash key)).answer=
        WordHashBucketLookup.lookup (WordHashLogicalRecords.logical edits.reverse) key.val ∧
      (decode (WordHashLazyBank.lookup final hash key)).pc=.done := by
  have h:=initialized_build capacity buckets hash values owners directory data edits hv ho hdir hd hb hi (by omega) (by omega)
  exact WordHashLazyBank.query_correct capacity buckets _ hash edits.reverse h.2.2 h.2.1 key hw hp

end DynamicLexBFS.WordHashLazyInsert
