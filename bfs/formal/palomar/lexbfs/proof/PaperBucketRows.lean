module
public import PaperLinearCursor

@[expose] public section

/-! Mathematical unordered-row representation. Pure split/merge lemmas have
arbitrary predicates; their actual costed clients use the closed affine hash
predicate in PaperLinearResize, not an unmetered callback. -/
namespace DynamicLexBFS.PaperBucketRows
open PaperHashBuckets PaperHashChain

def Rows (index : Nat → Nat) (table : Table) (records : List Entry) : Prop :=
  ∀ b, (table b).Perm (records.filter (fun entry => decide (index entry.1=b)))

def splitRoute (index : Nat → Nat) (pivot : Nat) (side : Nat → Bool) (key : Nat) : Nat :=
  if index key=pivot then if side key then 2*pivot else 2*pivot+1 else index key

theorem filter_equal (records : List Entry) (p q : Entry → Bool)
    (he : ∀ entry ∈ records,p entry=q entry) : records.filter p=records.filter q :=
  List.filter_congr he

theorem filter_nil (records : List Entry) (p : Entry → Bool) (h : ∀ entry∈records,p entry=false) :
    records.filter p=[] := by
  induction records with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.filter_cons,h entry (List.mem_cons_self),Bool.false_eq_true,ite_false]
    exact ih (fun item hi => h item (List.mem_cons_of_mem entry hi))

theorem split_left (index : Nat → Nat) (pivot : Nat) (side : Nat → Bool) (records : List Entry)
    (_hp : 0<pivot) (hr : ∀ key,pivot≤index key ∧ index key<2*pivot) :
    (records.filter (fun entry => decide (index entry.1=pivot))).filter (fun entry => side entry.1)=
      records.filter (fun entry => decide (splitRoute index pivot side entry.1=2*pivot)) := by
  rw [List.filter_filter]
  apply filter_equal
  intro entry _
  have h := hr entry.1
  unfold splitRoute
  by_cases he : index entry.1=pivot <;> cases side entry.1 <;> simp [he] <;> omega

theorem split_right (index : Nat → Nat) (pivot : Nat) (side : Nat → Bool) (records : List Entry)
    (_hp : 0<pivot) (hr : ∀ key,pivot≤index key ∧ index key<2*pivot) :
    (records.filter (fun entry => decide (index entry.1=pivot))).filter (fun entry => !(side entry.1))=
      records.filter (fun entry => decide (splitRoute index pivot side entry.1=2*pivot+1)) := by
  rw [List.filter_filter]
  apply filter_equal
  intro entry _
  have h := hr entry.1
  unfold splitRoute
  by_cases he : index entry.1=pivot <;> cases side entry.1 <;> simp [he] <;> omega

theorem split_other (index : Nat → Nat) (pivot : Nat) (side : Nat → Bool) (records : List Entry)
    (b : Nat) (hb : b≠pivot) (hl : b≠2*pivot) (hr : b≠2*pivot+1) :
    records.filter (fun entry => decide (splitRoute index pivot side entry.1=b))=
      records.filter (fun entry => decide (index entry.1=b)) := by
  apply filter_equal
  intro entry _
  unfold splitRoute
  by_cases he : index entry.1=pivot <;> cases side entry.1 <;> simp [he,Ne.symm hb,Ne.symm hl,Ne.symm hr]

theorem split_empty (index : Nat → Nat) (pivot : Nat) (side : Nat → Bool) (records : List Entry)
    (hp : 0<pivot) : records.filter (fun entry => decide (splitRoute index pivot side entry.1=pivot))=[] := by
  apply filter_nil
  intro entry _
  by_cases he : index entry.1=pivot
  · cases hs : side entry.1 <;> simp [splitRoute,he,hs] <;> omega
  · simp [splitRoute,he]

theorem outside_empty (index : Nat → Nat) (pivot : Nat) (records : List Entry)
    (hr : ∀ key,pivot≤index key ∧ index key<2*pivot) (b : Nat) (hb : 2*pivot≤b) :
    records.filter (fun entry => decide (index entry.1=b))=[] := by
  apply filter_nil
  intro entry _
  have h := hr entry.1
  simp only [decide_eq_false_iff_not]
  omega

def splitTable (table : Table) (pivot : Nat) (left right : List Entry) : Table :=
  write (write (write table pivot []) (2*pivot) left) (2*pivot+1) right

theorem split_rows (index : Nat → Nat) (pivot : Nat) (side : Nat → Bool) (table : Table)
    (records : List Entry) (hp : 0<pivot) (hr : ∀ key,pivot≤index key ∧ index key<2*pivot)
    (hm : Rows index table records) :
    Rows (splitRoute index pivot side) (splitTable table pivot
      ((table pivot).filter (fun entry => side entry.1))
      ((table pivot).filter (fun entry => !(side entry.1)))) records := by
  intro b
  by_cases hleft : b=2*pivot
  · subst b
    have he := (hm pivot).filter (fun entry => side entry.1)
    rw [split_left index pivot side records hp hr] at he
    simpa [splitTable,write,show 2*pivot≠2*pivot+1 by omega] using he
  · by_cases hright : b=2*pivot+1
    · subst b
      have he := (hm pivot).filter (fun entry => !(side entry.1))
      rw [split_right index pivot side records hp hr] at he
      simpa [splitTable,write] using he
    · by_cases hroot : b=pivot
      · subst b
        rw [split_empty index pivot side records hp]
        simp [splitTable,write,show pivot≠2*pivot by omega,show pivot≠2*pivot+1 by omega]
      · rw [split_other index pivot side records b hroot hleft hright]
        simpa [splitTable,write,hroot,hleft,hright] using hm b

theorem merge_filter (index : Nat → Nat) (pivot : Nat) (side : Nat → Bool) (records : List Entry)
    (hp : 0<pivot) (hr : ∀ key,pivot≤index key ∧ index key<2*pivot) :
    ((records.filter (fun entry => decide (splitRoute index pivot side entry.1=2*pivot)))++
      records.filter (fun entry => decide (splitRoute index pivot side entry.1=2*pivot+1))).Perm
      (records.filter (fun entry => decide (index entry.1=pivot))) := by
  rw [←split_left index pivot side records hp hr,←split_right index pivot side records hp hr]
  exact List.filter_append_perm _ _

def mergeTable (table : Table) (pivot : Nat) (row : List Entry) : Table :=
  write (write (write table (2*pivot) []) (2*pivot+1) []) pivot row

theorem merge_left (table : Table) (pivot : Nat) (row : List Entry) (hp : 0<pivot) :
    mergeTable table pivot row (2*pivot)=[] := by
  have hn : 2*pivot≠pivot := by omega
  have hn' : 2*pivot≠2*pivot+1 := by omega
  simp only [mergeTable,write,ite_eq_right hn,ite_eq_right hn',ite_true]

theorem merge_right (table : Table) (pivot : Nat) (row : List Entry) (_hp : 0<pivot) :
    mergeTable table pivot row (2*pivot+1)=[] := by
  have hn : 2*pivot+1≠pivot := by omega
  simp only [mergeTable,write,ite_eq_right hn,ite_true]

theorem merge_rows (index : Nat → Nat) (pivot : Nat) (side : Nat → Bool) (table : Table)
    (records : List Entry) (hp : 0<pivot) (hr : ∀ key,pivot≤index key ∧ index key<2*pivot)
    (hm : Rows (splitRoute index pivot side) table records) :
    Rows index (mergeTable table pivot (table (2*pivot)++table (2*pivot+1))) records := by
  intro b
  by_cases hroot : b=pivot
  · subst b
    have he := ((hm (2*pivot)).append (hm (2*pivot+1))).trans (merge_filter index pivot side records hp hr)
    simpa [mergeTable,write] using he
  · by_cases hleft : b=2*pivot
    · subst b
      rw [outside_empty index pivot records hr (2*pivot) (Nat.le_refl _)]
      simpa only [merge_left table pivot _ hp] using (List.Perm.refl ([] : List Entry))
    · by_cases hright : b=2*pivot+1
      · subst b
        rw [outside_empty index pivot records hr (2*pivot+1) (by omega)]
        simpa only [merge_right table pivot _ hp] using (List.Perm.refl ([] : List Entry))
      · rw [←split_other index pivot side records b hroot hleft hright]
        simpa [mergeTable,write,hroot,hleft,hright] using hm b

end DynamicLexBFS.PaperBucketRows
