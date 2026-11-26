module
public import WordHashDenseOccupancy

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLazyHeads
open WordHashLookupPacket

structure State (width : Nat) where
  values : Array (Word width)
  owners : Array (Word width)
  directory : Array (Word width)
  count : Word width

def cell {width : Nat} (data : Array (Word width)) (index : Nat) : Word width :=
  (data[index]?).getD (word width 0)

abbrev Marked {width : Nat} (state : State width) (key : Word width) : Prop :=
  (cell state.directory key.val).val < state.count.val ∧
    cell state.owners (cell state.directory key.val).val = key

def read {width : Nat} (state : State width) (key : Word width) : Word width :=
  if Marked state key then cell state.values key.val else word width 0

def start {width : Nat} (values owners directory : Array (Word width)) : State width :=
  ⟨values,owners,directory,word width 0⟩

def fresh {width : Nat} (state : State width) (key value : Word width) : State width :=
  ⟨state.values.setIfInBounds key.val value,
   state.owners.setIfInBounds state.count.val key,
   state.directory.setIfInBounds key.val state.count,
   word width (state.count.val+1)⟩

def write {width : Nat} (state : State width) (key value : Word width) : State width :=
  if key.val < state.values.size ∧ key.val < state.directory.size then
    if Marked state key then {state with values := state.values.setIfInBounds key.val value}
    else if state.count.val < state.owners.size then fresh state key value else state
  else state

structure Shape {width : Nat} (buckets : Nat) (state : State width) : Prop where
  values_size : state.values.size = buckets
  owners_size : state.owners.size = buckets
  directory_size : state.directory.size = buckets
  word_bound : buckets < 2^width
  count_bound : state.count.val ≤ buckets
  inverse : ∀ index, index < state.count.val →
    (cell state.owners index).val < buckets ∧
      (cell state.directory (cell state.owners index).val).val = index

theorem cell_write {width : Nat} (data : Array (Word width)) (index query : Nat)
    (value : Word width) (hi : index < data.size) :
    cell (data.setIfInBounds index value) query = if query=index then value else cell data query := by
  by_cases he : query=index
  · subst query
    simp only [cell,Array.getElem?_setIfInBounds_self_of_lt hi,Option.getD_some,ite_true]
  · simp only [cell,Array.getElem?_setIfInBounds_ne (Ne.symm he),he,ite_false]

theorem initialize_read {width : Nat} (values owners directory : Array (Word width))
    (key : Word width) : read (start values owners directory) key = word width 0 := by
  simp [read,Marked,start,word_value width 0 (Nat.two_pow_pos width)]

theorem initialize_shape {width : Nat} (buckets : Nat)
    (values owners directory : Array (Word width))
    (hv : values.size=buckets) (ho : owners.size=buckets) (hd : directory.size=buckets)
    (hw : buckets < 2^width) : Shape buckets (start values owners directory) := by
  refine ⟨hv,ho,hd,hw,?_,?_⟩
  · simp only [start,word_value width 0 (Nat.two_pow_pos width)];omega
  · intro index hi
    simp only [start,word_value width 0 (Nat.two_pow_pos width)] at hi
    omega

theorem fresh_marked {width : Nat} (state : State width) (key value query : Word width)
    (hd : key.val < state.directory.size) (ho : state.count.val < state.owners.size)
    (hw : state.count.val+1 < 2^width) :
    Marked (fresh state key value) query ↔ query=key ∨ Marked state query := by
  have hc := word_value width (state.count.val+1) hw
  by_cases he : query=key
  · subst query
    simp only [Marked,fresh,cell_write _ _ _ _ hd,ite_true,hc,cell_write _ _ _ _ ho]
    simp
  · have hval : query.val ≠ key.val := fun hv => he (Fin.ext hv)
    simp only [Marked,fresh,cell_write _ _ _ _ hd,hval,ite_false,hc,cell_write _ _ _ _ ho,
      he,false_or]
    by_cases hs : (cell state.directory query.val).val = state.count.val
    · simp only [hs,ite_true]
      constructor
      · intro h;exact False.elim (he h.2.symm)
      · intro h;omega
    · simp only [hs,ite_false]
      constructor <;> intro h <;> exact ⟨by omega,h.2⟩

theorem fresh_read {width : Nat} (state : State width) (key value query : Word width)
    (hv : key.val < state.values.size) (hd : key.val < state.directory.size)
    (ho : state.count.val < state.owners.size) (hw : state.count.val+1 < 2^width) :
    read (fresh state key value) query = if query=key then value else read state query := by
  have hm:=fresh_marked state key value query hd ho hw
  unfold read
  by_cases he : query=key
  · subst query
    rw [ite_eq_left (hm.mpr (Or.inl rfl))]
    simp only [fresh,cell_write _ _ _ _ hv,ite_true]
  · have hval : query.val ≠ key.val := fun h => he (Fin.ext h)
    have hm' : Marked (fresh state key value) query ↔ Marked state query := by simpa only [he,false_or] using hm
    simp only [hm']
    simp only [fresh,cell_write _ _ _ _ hv,hval,ite_false,he]

theorem full_marked {width : Nat} (buckets : Nat) (state : State width)
    (hs : Shape buckets state) (hf : state.count.val=buckets)
    (key : Word width) (hk : key.val < buckets) : Marked state key := by
  let names:=List.range state.count.val
  let slot:=fun index => (cell state.owners index).val
  have hb : ∀ index ∈ names,slot index < names.length := by
    intro index hi
    have h:=hs.inverse index (List.mem_range.mp hi)
    simpa only [names,List.length_range,hf] using h.1
  have hinj : ∀ left ∈ names,∀ right ∈ names,slot left=slot right → left=right := by
    intro left hl right hr he
    have hleft:=(hs.inverse left (List.mem_range.mp hl)).2
    have hright:=(hs.inverse right (List.mem_range.mp hr)).2
    change (cell state.owners left).val=(cell state.owners right).val at he
    rw [he,hright] at hleft
    exact hleft.symm
  obtain ⟨index,hi,he⟩:=WordHashDenseOccupancy.finite_full names slot List.nodup_range
    hb hinj key.val (by simpa only [names,List.length_range,hf] using hk)
  have hp:=hs.inverse index (List.mem_range.mp hi)
  change (cell state.owners index).val=key.val at he
  have heq : cell state.owners index=key := Fin.ext he
  rw [heq] at hp
  exact ⟨by rw [hp.2];exact List.mem_range.mp hi,by rw [hp.2];exact heq⟩

theorem write_read {width : Nat} (buckets : Nat) (state : State width)
    (hs : Shape buckets state) (key value query : Word width) (hk : key.val < buckets) :
    read (write state key value) query = if query=key then value else read state query := by
  have hv : key.val < state.values.size := by rw [hs.values_size];exact hk
  have hd : key.val < state.directory.size := by rw [hs.directory_size];exact hk
  unfold write
  rw [ite_eq_left ⟨hv,hd⟩]
  by_cases hm : Marked state key
  · rw [ite_eq_left hm]
    by_cases he : query=key
    · subst query
      simpa only [read,cell_write _ _ _ _ hv,ite_true] using
        (ite_eq_left hm : (if Marked state key then value else word width 0)=value)
    · have hval : query.val ≠ key.val := fun h => he (Fin.ext h)
      simp only [read,cell_write _ _ _ _ hv,hval,ite_false,he]
  · rw [ite_eq_right hm]
    have ho : state.count.val < state.owners.size := by
      rw [hs.owners_size]
      by_cases hn : state.count.val < buckets
      · exact hn
      · exact False.elim (hm (full_marked buckets state hs (by have h:=hs.count_bound;omega) key hk))
    rw [ite_eq_left ho]
    exact fresh_read state key value query hv hd ho (by have h:=hs.word_bound;rw [hs.owners_size] at ho;omega)

theorem fresh_shape {width : Nat} (buckets : Nat) (state : State width)
    (hs : Shape buckets state) (key value : Word width) (hk : key.val < buckets)
    (hm : ¬Marked state key) : Shape buckets (fresh state key value) := by
  have hc : state.count.val < buckets := by
    by_cases hn : state.count.val < buckets
    · exact hn
    · exact False.elim (hm (full_marked buckets state hs (by have h:=hs.count_bound;omega) key hk))
  have hw : state.count.val+1 < 2^width := by have h:=hs.word_bound;omega
  have ho : state.count.val < state.owners.size := by rw [hs.owners_size];exact hc
  have hd : key.val < state.directory.size := by rw [hs.directory_size];exact hk
  refine ⟨?_,?_,?_,hs.word_bound,?_,?_⟩
  · simp only [fresh,Array.size_setIfInBounds];exact hs.values_size
  · simp only [fresh,Array.size_setIfInBounds];exact hs.owners_size
  · simp only [fresh,Array.size_setIfInBounds];exact hs.directory_size
  · simp only [fresh,word_value width _ hw];omega
  · intro index hi
    simp only [fresh,word_value width _ hw] at hi
    by_cases he : index=state.count.val
    · subst index
      simp only [fresh,cell_write _ _ _ _ ho,ite_true,cell_write _ _ _ _ hd]
      exact ⟨hk,True.intro⟩
    · have hiold : index<state.count.val := by omega
      have hp:=hs.inverse index hiold
      have howner : cell state.owners index ≠ key := by
        intro heq
        have hdir : (cell state.directory key.val).val=index := by simpa only [heq] using hp.2
        apply hm
        exact ⟨by rw [hdir];exact hiold,by rw [hdir];exact heq⟩
      have hval : (cell state.owners index).val ≠ key.val := fun h => howner (Fin.ext h)
      simpa only [fresh,cell_write _ _ _ _ ho,he,ite_false,
        cell_write _ _ _ _ hd,hval] using hp

theorem write_shape {width : Nat} (buckets : Nat) (state : State width)
    (hs : Shape buckets state) (key value : Word width) (hk : key.val < buckets) :
    Shape buckets (write state key value) := by
  have hv : key.val < state.values.size := by rw [hs.values_size];exact hk
  have hd : key.val < state.directory.size := by rw [hs.directory_size];exact hk
  unfold write
  rw [ite_eq_left ⟨hv,hd⟩]
  by_cases hm : Marked state key
  · rw [ite_eq_left hm]
    exact ⟨by simpa only [Array.size_setIfInBounds] using hs.values_size,
      hs.owners_size,hs.directory_size,hs.word_bound,hs.count_bound,hs.inverse⟩
  · rw [ite_eq_right hm]
    by_cases ho : state.count.val < state.owners.size
    · rw [ite_eq_left ho];exact fresh_shape buckets state hs key value hk hm
    · rw [ite_eq_right ho];exact hs

def run {width : Nat} (state : State width) : List (Word width × Word width) → State width
  | [] => state
  | (key,value)::rest => run (write state key value) rest

def effects {width : Nat} (view : Word width → Word width) :
    List (Word width × Word width) → Word width → Word width
  | [] => view
  | (key,value)::rest => effects (fun query => if query=key then value else view query) rest

theorem history {width : Nat} (buckets : Nat) (state : State width)
    (hs : Shape buckets state) (edits : List (Word width × Word width))
    (hk : ∀ edit ∈ edits, edit.1.val < buckets) :
    Shape buckets (run state edits) ∧
      read (run state edits) = effects (read state) edits := by
  induction edits generalizing state with
  | nil => exact ⟨hs,rfl⟩
  | cons edit rest ih =>
    have hkey:=hk edit List.mem_cons_self
    have htail : ∀ entry ∈ rest,entry.1.val < buckets := by
      intro entry he;exact hk entry (List.mem_cons_of_mem _ he)
    have hnext:=ih (write state edit.1 edit.2) (write_shape buckets state hs edit.1 edit.2 hkey) htail
    refine ⟨hnext.1,?_⟩
    change read (run (write state edit.1 edit.2) rest) = _
    rw [hnext.2]
    have heq : read (write state edit.1 edit.2) =
        fun query => if query=edit.1 then edit.2 else read state query := by
      funext query;exact write_read buckets state hs edit.1 edit.2 query hkey
    rw [heq]
    rfl

theorem initialized_history {width : Nat} (buckets : Nat)
    (values owners directory : Array (Word width))
    (hv : values.size=buckets) (ho : owners.size=buckets) (hd : directory.size=buckets)
    (hw : buckets < 2^width) (edits : List (Word width × Word width))
    (hk : ∀ edit ∈ edits,edit.1.val < buckets) :
    Shape buckets (run (start values owners directory) edits) ∧
      read (run (start values owners directory) edits) = effects (fun _ => word width 0) edits := by
  have h:=history buckets (start values owners directory)
    (initialize_shape buckets values owners directory hv ho hd hw) edits hk
  refine ⟨h.1,?_⟩
  rw [h.2]
  have heq : read (start values owners directory) = fun _ => word width 0 := by
    funext key;exact initialize_read values owners directory key
  rw [heq]

theorem start_preserves_buffers {width : Nat} (values owners directory : Array (Word width)) :
    (start values owners directory).values=values ∧
    (start values owners directory).owners=owners ∧
    (start values owners directory).directory=directory := ⟨rfl,rfl,rfl⟩

end DynamicLexBFS.WordHashLazyHeads
