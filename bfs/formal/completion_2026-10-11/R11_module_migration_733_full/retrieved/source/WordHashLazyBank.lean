module
public import WordHashLazyHeads
public import WordHashPackedWrite
public import WordHashModelQuery

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLazyBank
open WordHashLookupPacket

structure State (width : Nat) where
  heads : WordHashLazyHeads.State width
  data : Array (Word width)
  count : Word width

def start {width : Nat} (values owners directory data : Array (Word width)) : State width :=
  ⟨WordHashLazyHeads.start values owners directory,data,word width 0⟩

def load {width : Nat} (state : State width) (address : Word width) :
    Option (WordHashLookupPacketExec.Record width) :=
  if state.count.val < address.val then none else WordHashPackedArray.read width state.data address

def project {width : Nat} (buckets : Nat) (state : State width) : WordHashGlobalBuild.State width :=
  ⟨Array.ofFn (fun index : Fin buckets => WordHashLazyHeads.read state.heads (word width index.val)),
   Array.ofFn (fun index : Fin (state.data.size/4) => load state (word width (index.val+1))),
   state.count.val⟩

def lookup {width buckets : Nat} (state : State width) (hash : Word width → Fin buckets)
    (key : Word width) : Packet width :=
  WordHashLookupPacketExec.run (word width (5*(state.count.val+1)+1)).val (load state)
    (encode width (WordHashLookupMachine.initial (word width (state.count.val+1)).val
      (WordHashLazyHeads.read state.heads (word width (hash key).val)).val key.val))

theorem load_zero {width : Nat} (state : State width) : load state (word width 0)=none := by
  simp only [load,word_value width 0 (Nat.two_pow_pos width),Nat.not_lt_zero,ite_false,
    WordHashPackedArray.read,true_or,ite_true]

theorem load_outside {width : Nat} (state : State width) (address : Word width)
    (ha : state.data.size/4 < address.val) : load state address=none := by
  by_cases hc : state.count.val < address.val
  · simp only [load,hc,ite_true]
  · simp only [load,hc,ite_false,WordHashPackedArray.read,ha,or_true,ite_true]

theorem load_empty {width : Nat} (state : State width) (hz : state.count.val=0)
    (address : Word width) : load state address=none := by
  by_cases ha : address.val=0
  · simp only [load,hz,ha,Nat.lt_irrefl,ite_false,WordHashPackedArray.read,true_or,ite_true]
  · have hp : 0<address.val := by omega
    simp only [load,hz,hp,ite_true]

theorem data_cell {width : Nat} (buckets : Nat) (state : State width) (index : Nat)
    (hi : index < state.data.size/4) :
    ((project buckets state).data[index]?).getD none = load state (word width (index+1)) := by
  have hb : index < (project buckets state).data.size := by
    simpa only [project,Array.size_ofFn] using hi
  rw [Array.getElem?_eq_getElem hb]
  simp only [project,Option.getD_some,Array.getElem_ofFn]

theorem load_refinement {width : Nat} (buckets : Nat) (state : State width) :
    load state = WordHashLookupArray.read (project buckets state).data := by
  funext address
  by_cases hz : address.val=0
  · have heq : address=word width 0 := Fin.ext (by rw [word_value width 0 (Nat.two_pow_pos width)];exact hz)
    subst address
    rw [load_zero]
    simp only [WordHashLookupArray.read,word_value width 0 (Nat.two_pow_pos width),ite_true]
  · by_cases hi : address.val-1 < state.data.size/4
    · have ha : address.val-1+1=address.val := by omega
      have heq : word width (address.val-1+1)=address := by
        rw [ha];exact WordHashLookupPacketExec.cursor_word width address
      simp only [WordHashLookupArray.read,hz,ite_false,data_cell buckets state _ hi,heq]
    · have ha : state.data.size/4 < address.val := by omega
      rw [load_outside state address ha]
      have hb : (project buckets state).data.size ≤ address.val-1 := by
        simp only [project,Array.size_ofFn];omega
      simp only [WordHashLookupArray.read,hz,ite_false,Array.getElem?_eq_none hb,Option.getD_none]

theorem project_head {width : Nat} (buckets : Nat) (state : State width) (index : Fin buckets) :
    WordHashGlobalBuild.head (project buckets state) index =
      WordHashLazyHeads.read state.heads (word width index.val) := by
  simp only [WordHashGlobalBuild.head,project,Array.getElem?_ofFn,index.isLt,dite_true,Option.getD_some]

theorem start_model {width : Nat} (capacity buckets : Nat)
    (hash : Word width → Fin buckets) (values owners directory data : Array (Word width))
    (hd : data.size=4*capacity) :
    WordHashGlobalBuild.Model hash capacity [] (project buckets (start values owners directory data)) := by
  have hz : (start values owners directory data).count.val=0 := word_value width 0 (Nat.two_pow_pos width)
  refine ⟨by simp only [project,Array.size_ofFn],?_,hz,Nat.zero_le _,?_,?_,?_⟩
  · simp only [project,Array.size_ofFn,start,hd,Nat.mul_div_cancel_left _ (by decide : 0<4)]
  · intro index
    rw [project_head]
    simp only [start,WordHashLazyHeads.initialize_read,word_value width 0 (Nat.two_pow_pos width)]
    exact Nat.le_refl _
  · intro index _
    by_cases hi : index<data.size/4
    · rw [data_cell buckets _ index (by exact hi)]
      exact load_empty _ hz _
    · have hb : (project buckets (start values owners directory data)).data.size ≤ index := by
        simp only [project,Array.size_ofFn,start];omega
      simp only [Array.getElem?_eq_none hb,Option.getD_none]
  · intro index
    rw [project_head]
    simp only [start,WordHashLazyHeads.initialize_read,word_value width 0 (Nat.two_pow_pos width)]
    exact WordHashLinkedLookup.Chain.nil

theorem lookup_refinement {width : Nat} (capacity buckets : Nat) (state : State width)
    (hash : Word width → Fin buckets) (key : Word width)
    (hd : state.data.size=4*capacity) (hw : 18<2^width) (hp : 4*capacity<2^width) :
    lookup state hash key =
      WordHashReservedLookup.lookup (WordHashGlobalTable.finish width (project buckets state)) hash key := by
  have hcap : (project buckets state).data.size=capacity := by
    simp only [project,Array.size_ofFn,hd,Nat.mul_div_cancel_left _ (by decide : 0<4)]
  have hload : WordHashPackedArray.read width (WordHashPackedArray.pack width (project buckets state).data) = load state := by
    funext address
    rw [WordHashPackedArray.read_pack width _ address (by omega) (by rw [hcap];exact hp)]
    exact (congrFun (load_refinement buckets state) address).symm
  have hsize : (WordHashGlobalTable.finish width (project buckets state)).data.size/4 < 2^width := by
    simp only [WordHashGlobalTable.finish,WordHashPackedArray.size,hcap,Nat.mul_div_cancel_left _ (by decide : 0<4)]
    omega
  rw [WordHashReservedLookup.packet_equivalent width buckets _ hash key hw hsize]
  change lookup state hash key = WordHashLookupPacketExec.run _
    (WordHashPackedArray.read width (WordHashPackedArray.pack width (project buckets state).data)) _
  rw [hload]
  simp only [lookup,WordHashGlobalLookup.budget,WordHashGlobalLookup.initialState,
    WordHashGlobalLookup.fuel,WordHashGlobalLookup.head,WordHashGlobalTable.finish,
    project,WordHashLookupPacketExec.cursor_word,Array.getElem?_ofFn,(hash key).isLt,dite_true,Option.getD_some]

theorem query_correct {width : Nat} (capacity buckets : Nat) (state : State width)
    (hash : Word width → Fin buckets) (records : List (WordHashGlobalBuild.Entry width))
    (hm : WordHashGlobalBuild.Model hash capacity records (project buckets state))
    (hd : state.data.size=4*capacity) (key : Word width)
    (hw : 18<2^width) (hp : 5*(capacity+1)+1<2^width) :
    (decode (lookup state hash key)).answer=WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) key.val ∧
      (decode (lookup state hash key)).pc=.done := by
  rw [lookup_refinement capacity buckets state hash key hd hw (by omega)]
  exact WordHashModelQuery.result width capacity buckets hash records _ hm key hw hp

theorem start_query {width : Nat} (capacity buckets : Nat)
    (hash : Word width → Fin buckets) (values owners directory data : Array (Word width))
    (hd : data.size=4*capacity) (key : Word width)
    (hw : 18<2^width) (hp : 5*(capacity+1)+1<2^width) :
    (decode (lookup (start values owners directory data) hash key)).answer=none ∧
      (decode (lookup (start values owners directory data) hash key)).pc=.done :=
  query_correct capacity buckets _ hash [] (start_model capacity buckets hash values owners directory data hd) hd key hw hp

theorem packed_write_raw {width : Nat} (capacity : Nat) (data : Array (Word width))
    (index : Word width) (stored : Option (WordHashLookupPacketExec.Record width))
    (hi : index.val<capacity) (hw : 4*capacity<2^width) :
    WordHashPackedWrite.write width data index stored = WordHashPackedWrite.rawWrite width data index.val stored := by
  have h0 : 4*index.val<2^width := by omega
  have h1 : 4*index.val+1<2^width := by omega
  have h2 : 4*index.val+2<2^width := by omega
  have h3 : 4*index.val+3<2^width := by omega
  simp only [WordHashPackedWrite.write,WordHashPackedWrite.rawWrite,
    word_value width _ h0,word_value width _ h1,word_value width _ h2,word_value width _ h3]

theorem packed_write_read {width : Nat} (capacity : Nat) (data : Array (Word width))
    (index address : Word width) (stored : Option (WordHashLookupPacketExec.Record width))
    (hd : data.size=4*capacity) (hi : index.val<capacity) (hw : 4*capacity<2^width)
    (hone : 1<2^width) :
    WordHashPackedArray.read width (WordHashPackedWrite.write width data index stored) address =
      if address.val=index.val+1 then stored else WordHashPackedArray.read width data address := by
  rw [packed_write_raw capacity data index stored hi hw]
  have hs : (WordHashPackedWrite.rawWrite width data index.val stored).size/4=capacity := by
    rw [WordHashPackedWrite.size,hd,Nat.mul_div_cancel_left _ (by decide : 0<4)]
  have hdiv : data.size/4=capacity := by rw [hd,Nat.mul_div_cancel_left _ (by decide : 0<4)]
  by_cases hz : address.val=0
  · have hn : ¬0=index.val+1 := by omega
    simp only [WordHashPackedArray.read,hz,true_or,ite_true,hn,ite_false]
  · by_cases hb : capacity<address.val
    · have hn : address.val ≠ index.val+1 := by omega
      simp only [WordHashPackedArray.read,hs,hdiv,hb,or_true,ite_true,hn,ite_false]
    · have h0 : 4*(address.val-1)<2^width := by omega
      have h1 : 4*(address.val-1)+1<2^width := by omega
      have h2 : 4*(address.val-1)+2<2^width := by omega
      have h3 : 4*(address.val-1)+3<2^width := by omega
      have hbound : 4*index.val+3<data.size := by omega
      simp only [WordHashPackedArray.read,hs,hdiv,hz,hb,false_or,ite_false,
        word_value width _ h0,word_value width _ h1,word_value width _ h2,word_value width _ h3]
      have c0:=WordHashPackedWrite.cell width data index.val (address.val-1) 0 stored hbound (by decide)
      have c1:=WordHashPackedWrite.cell width data index.val (address.val-1) 1 stored hbound (by decide)
      have c2:=WordHashPackedWrite.cell width data index.val (address.val-1) 2 stored hbound (by decide)
      have c3:=WordHashPackedWrite.cell width data index.val (address.val-1) 3 stored hbound (by decide)
      simp only [Nat.add_zero] at c0
      rw [c0,c1,c2,c3]
      by_cases he : address.val=index.val+1
      · have hr : address.val-1=index.val := by omega
        simp only [hr,ite_true]
        rw [ite_eq_left he]
        cases stored with
        | none => simp only [WordHashPackedArray.field,word_value width 0 (Nat.two_pow_pos width),ite_true]
        | some node => simp only [WordHashPackedArray.field,word_value width 1 hone,Nat.one_ne_zero,ite_false]
      · have hr : address.val-1≠index.val := by omega
        simp only [hr,he,ite_false]

def append {width : Nat} (state : State width) (node : WordHashLookupPacketExec.Record width) : State width :=
  {state with data := WordHashPackedWrite.write width state.data state.count (some node),
              count := word width (state.count.val+1)}

theorem append_load {width : Nat} (capacity : Nat) (state : State width)
    (node : WordHashLookupPacketExec.Record width) (address : Word width)
    (hd : state.data.size=4*capacity) (hi : state.count.val<capacity)
    (hw : 4*capacity<2^width) (hone : 1<2^width) :
    load (append state node) address =
      if address.val=state.count.val+1 then some node else load state address := by
  have hc : (word width (state.count.val+1)).val=state.count.val+1 :=
    word_value width _ (by omega)
  simp only [load,append,hc]
  rw [packed_write_read capacity state.data state.count address (some node) hd hi hw hone]
  by_cases he : address.val=state.count.val+1
  · simp only [he,ite_true,Nat.lt_irrefl,ite_false]
  · by_cases ha : state.count.val<address.val
    · have hb : state.count.val+1<address.val := by omega
      simp only [hb,ha,he,ite_true,ite_false]
    · have hb : ¬state.count.val+1<address.val := by omega
      simp only [hb,ha,he,ite_false]

theorem append_data {width : Nat} (capacity buckets : Nat) (state : State width)
    (node : WordHashLookupPacketExec.Record width)
    (hd : state.data.size=4*capacity) (hi : state.count.val<capacity)
    (hw : 4*capacity<2^width) (hone : 1<2^width) :
    (project buckets (append state node)).data =
      (project buckets state).data.setIfInBounds state.count.val (some node) := by
  have hraw : (append state node).data.size=state.data.size := by
    simp only [append,packed_write_raw capacity state.data state.count (some node) hi hw,WordHashPackedWrite.size]
  have hsize : (project buckets state).data.size=capacity := by
    simp only [project,Array.size_ofFn,hd,Nat.mul_div_cancel_left _ (by decide : 0<4)]
  apply Array.ext
  · simp only [project,Array.size_ofFn,Array.size_setIfInBounds,hraw]
  · intro index hl hr
    have hb : index<capacity := by rw [Array.size_setIfInBounds,hsize] at hr;exact hr
    have hword : (word width (index+1)).val=index+1 := word_value width _ (by omega)
    have hc:=data_cell buckets (append state node) index (by rw [hraw,hd,Nat.mul_div_cancel_left _ (by decide : 0<4)];exact hb)
    rw [append_load capacity state node _ hd hi hw hone,hword] at hc
    have hold:=data_cell buckets state index (by rw [hd,Nat.mul_div_cancel_left _ (by decide : 0<4)];exact hb)
    have hin : state.count.val<(project buckets state).data.size := by rw [hsize];exact hi
    have hright : (((project buckets state).data.setIfInBounds state.count.val (some node))[index]?).getD none =
        if index=state.count.val then some node else load state (word width (index+1)) := by
      by_cases he : index=state.count.val
      · subst index
        simp only [Array.getElem?_setIfInBounds_self_of_lt hin,Option.getD_some,ite_true]
      · simp only [Array.getElem?_setIfInBounds_ne (Ne.symm he),he,ite_false,hold]
    have heq : (((project buckets (append state node)).data)[index]?).getD none =
        (((project buckets state).data.setIfInBounds state.count.val (some node))[index]?).getD none := by
      rw [hc,hright]
      have he : index+1=state.count.val+1 ↔ index=state.count.val := by omega
      simp only [he]
    simpa only [Array.getElem?_eq_getElem hl,Array.getElem?_eq_getElem hr,Option.getD_some] using heq

end DynamicLexBFS.WordHashLazyBank
