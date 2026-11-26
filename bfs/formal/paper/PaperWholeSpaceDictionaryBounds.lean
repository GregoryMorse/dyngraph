module
public import PaperWholeSpaceDictionary

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. Full dictionary operation storage
under its OLD input model. The intermediate table has actual post-request Rows
and the OLD cursor; its capacity need not equal its changed record count. -/
namespace DynamicLexBFS.PaperWholeSpaceDictionaryBounds
open IndexedCost PaperHashBuckets PaperHashChain PaperBucketRows PaperAffineHash PaperLinearCursor
open PaperCertificateSpaceModel PaperCertificateSpaceCounts PaperWholeSpaceDictionary

theorem lookup_frames (frames : Nat) (row : List Entry) (query : Nat) :
    ∀ point,point∈lookupFrames frames row query → point≤frames+row.length := by
  induction row generalizing frames with
  | nil =>
    intro point member
    have same:=List.mem_singleton.mp member;subst point
    exact Nat.le_refl _
  | cons entry rest ih =>
    rcases entry with ⟨key,value⟩
    intro point member
    by_cases found : key=query
    · simp only [lookupFrames,ite_eq_left found,List.mem_singleton] at member
      subst point
      simp only [List.length_cons];omega
    · have tail:=ih (frames+1)
      simp only [lookupFrames,ite_eq_right found,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at member
      simp only [List.length_cons]
      rcases member with rfl | recurse | rfl
      · omega
      · have bound:=tail point recurse;omega
      · omega

theorem erase_length (row : List Entry) (query : Nat) :
    (PaperHashChain.eraseList row query).value.length≤row.length := by
  rw [(erase_refines row query).1]
  exact List.length_filter_le _ _

theorem erase_frames (frames : Nat) (row : List Entry) (query : Nat) :
    ∀ point,point∈eraseFrames frames row query → point.1+point.2≤frames+row.length := by
  induction row generalizing frames with
  | nil =>
    intro point member
    have same:=List.mem_singleton.mp member;subst point
    exact Nat.le_refl _
  | cons entry rest ih =>
    have tail:=ih (frames+1)
    intro point member
    simp only [eraseFrames,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at member
    rcases member with rfl | recurse | rfl
    · change frames+0≤frames+(entry::rest).length;omega
    · have bound:=tail point recurse
      simp only [List.length_cons];omega
    · have length:=erase_length (entry::rest) query
      change frames+(PaperHashChain.eraseList (entry::rest) query).value.length≤frames+(entry::rest).length
      omega

theorem row_length {width : Nat} (c : Cursor) (seed : Seed width) (table : Table) (records : List Entry)
    (rows : Rows (route c seed) table records) (b : Nat) : (table b).length≤records.length := by
  rw [(rows b).length_eq]
  exact List.length_filter_le _ _

theorem rows_mass {width : Nat} (c : Cursor) (seed : Seed width) (table : Table) (records : List Entry)
    (valid : Valid c) (room : c.bits+1≤width) (rows : Rows (route c seed) table records) :
    mass (fun b => (table b).length) (List.range (2*capacity c))=records.length := by
  have lengths : (fun b => (table b).length)=(fun b => (records.filter
      (fun entry => decide (route c seed entry.1=b))).length):=by
    funext b;exact (rows b).length_eq
  rw [lengths,bucket_mass]
  have same : records.filter (fun entry => decide (route c seed entry.1<2*capacity c))=records:=by
    apply List.filter_eq_self.mpr
    intro entry _
    exact decide_eq_true (route_range c valid room seed entry.1).2
  rw [same]

theorem words_rows {width : Nat} (seed : Seed width) (state : PaperLinearDictionary.State) (records : List Entry)
    (valid : Valid state.cursor) (room : state.cursor.bits+1≤width)
    (rows : Rows (route state.cursor seed) state.table records) :
    dictionaryWords state=3*records.length+2*capacity state.cursor+3 := by
  unfold dictionaryWords
  rw [rows_mass state.cursor seed state.table records valid room rows]

theorem request_bound {width : Nat} (seed : Seed width) (state : PaperLinearDictionary.State) (records : List Entry)
    (action : Action width) (model : PaperLinearDictionary.Model seed state records) (room : state.cursor.bits+1≤width) :
    ∀ point,point∈requestPoints state seed action → point≤128*(records.length+1) := by
  let row:=state.table (route state.cursor seed (key action))
  have length : row.length≤records.length:=row_length state.cursor seed state.table records model.rows _
  have resident:=(PaperCertificateSpaceDictionary.bound seed state records model room).1
  have cap : capacity state.cursor≤records.length+1:=by rw [model.cap_eq,model.count_eq];omega
  have changed:=PaperRowCounter.after_one records model.words.1 action
  have nextRows : Rows (route state.cursor seed) (middle state seed action).table (after records action):=
    PaperLinearRequest.request_rows state.cursor seed state.table state.count records action model.rows
  have nextWords:=words_rows seed (middle state seed action) (after records action) model.valid room nextRows
  have nextCursor : (middle state seed action).cursor=state.cursor:=rfl
  rw [nextCursor] at nextWords
  have lookupBound : ∀ point,point∈(lookupFrames 0 row (key action)).map
      (fun f => dictionaryWords state+8*f+32) → point≤128*(records.length+1):=by
    intro point member
    obtain ⟨f,actual,same⟩:=List.mem_map.mp member
    subst point
    have frames:=lookup_frames 0 row (key action) f actual
    simp only [Nat.zero_add] at frames
    omega
  have eraseBound : ∀ point,point∈(eraseFrames 0 row (key action)).map
      (fun p => dictionaryWords state+8*p.1+3*p.2+48) → point≤128*(records.length+1):=by
    intro point member
    obtain ⟨p,actual,same⟩:=List.mem_map.mp member
    subst point
    have frames:=erase_frames 0 row (key action) p actual
    simp only [Nat.zero_add] at frames
    omega
  have ending : dictionaryWords state+dictionaryWords (middle state seed action)+32≤128*(records.length+1):=by omega
  intro point member
  cases action <;>
    simp only [requestPoints,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  · rcases member with inside | rfl
    · exact lookupBound point inside
    · exact ending
  · rcases member with before | rfl
    · rcases before with lookup | erase
      · exact lookupBound point lookup
      · exact eraseBound point erase
    · exact ending
  · rcases member with before | rfl
    · rcases before with lookup | erase
      · exact lookupBound point lookup
      · exact eraseBound point erase
    · exact ending

theorem repair_bound {width : Nat} (seed : Seed width) (state : PaperLinearDictionary.State) (records : List Entry)
    (valid : Valid state.cursor) (room : state.cursor.bits+1≤width)
    (rows : Rows (route state.cursor seed) state.table records) :
    ∀ point,point∈repairPoints state seed → point≤16*(records.length+capacity state.cursor)+48 := by
  have resident:=words_rows seed state records valid room rows
  intro point member
  by_cases grows : capacity state.cursor<state.count
  · simp only [repairPoints,ite_eq_left grows] at member
    obtain ⟨word,inside,same⟩:=List.mem_map.mp member
    subst point
    obtain ⟨stage,actual,same⟩:=List.mem_map.mp inside
    subst word
    have frames:=partition_frames state.cursor seed 0 (state.table (capacity state.cursor)) stage actual
    have length:=row_length state.cursor seed state.table records rows (capacity state.cursor)
    simp only [Nat.zero_add] at frames
    rw [capacity_grow]
    omega
  · by_cases shrinks : max 1 state.count<capacity state.cursor
    · simp only [repairPoints,ite_eq_right grows,ite_eq_left shrinks] at member
      obtain ⟨word,inside,same⟩:=List.mem_map.mp member
      subst point
      obtain ⟨stage,actual,same⟩:=List.mem_map.mp inside
      subst word
      have capacityPositive : 1<capacity state.cursor:=by omega
      have capacityChange:=capacity_shrink state.cursor valid capacityPositive
      have frames:=append_frames 0 (state.table (2*capacity (shrink state.cursor)))
        (state.table (2*capacity (shrink state.cursor)+1)) stage actual
      have left:=row_length state.cursor seed state.table records rows (2*capacity (shrink state.cursor))
      have right:=row_length state.cursor seed state.table records rows (2*capacity (shrink state.cursor)+1)
      simp only [Nat.zero_add] at frames
      omega
    · simp only [repairPoints,ite_eq_right grows,ite_eq_right shrinks,List.mem_singleton] at member
      subst point
      omega

theorem choose_bits (c : Cursor) (count : Nat) : (PaperLinearPolicy.choose c count).bits≤c.bits+1 := by
  have grown : (grow c).bits≤c.bits+1:=by unfold grow;split <;> dsimp only <;> omega
  have shrunk:=shrink_bits c
  unfold PaperLinearPolicy.choose
  split
  · exact grown
  · split
    · omega
    · omega

theorem step_bound {width : Nat} (seed : Seed width) (state : PaperLinearDictionary.State) (records : List Entry)
    (action : Action width) (model : PaperLinearDictionary.Model seed state records) (room : state.cursor.bits+2≤width) :
    ∀ point,point∈stepPoints state seed action → point≤128*(records.length+1) := by
  have oldRoom : state.cursor.bits+1≤width:=by omega
  have resident:=(PaperCertificateSpaceDictionary.bound seed state records model oldRoom).1
  have cap : capacity state.cursor≤records.length+1:=by rw [model.cap_eq,model.count_eq];omega
  have changed:=PaperRowCounter.after_one records model.words.1 action
  have nextRows : Rows (route state.cursor seed) (middle state seed action).table (after records action):=
    PaperLinearRequest.request_rows state.cursor seed state.table state.count records action model.rows
  have repaired:=repair_bound seed (middle state seed action) (after records action) model.valid oldRoom nextRows
  have nextCursor : (middle state seed action).cursor=state.cursor:=rfl
  have final:=PaperLinearDictionary.step_correct seed state records action model room
  have finalRoom : (PaperLinearDictionary.step state.cursor seed state.table state.count action).value.1.cursor.bits+1≤width:=by
    rw [final.2.1]
    have bits:=choose_bits state.cursor (after records action).length
    omega
  have returned:=(PaperCertificateSpaceDictionary.bound seed _ _ final.1 finalRoom).1
  intro point member
  simp only [stepPoints,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with before | same
  · rcases before with request | repair
    · exact request_bound seed state records action model oldRoom point request
    · obtain ⟨word,inside,equal⟩:=List.mem_map.mp repair
      subst point
      have allocated:=repaired word inside
      rw [nextCursor] at allocated
      omega
  · subst point
    omega

end DynamicLexBFS.PaperWholeSpaceDictionaryBounds
