module
public import CircularProgram

@[expose] public section

/-! Field-frame and splice facts for the optional-link representation.
These facts concern actual pointer stores, including null values. -/
namespace DynamicLexBFS.CircularEdits
open CircularStore CircularProgram
variable {κ : Type} [DecidableEq κ]

omit [DecidableEq κ] in
theorem some_fresh (v h : κ) (xs : List κ) (hv : v ∉ h :: xs) :
    some v ∉ some h :: xs.map some := by
  intro hm
  rcases List.mem_cons.mp hm with he | hm
  · exact hv (List.mem_cons.mpr (Or.inl (Option.some.inj he)))
  · obtain ⟨w,hw,he⟩ := List.mem_map.mp hm
    exact hv (List.mem_cons_of_mem h ((Option.some.inj he) ▸ hw))

theorem set_frame (state : State κ) (field : IndexedLinks.Field) (key : κ) (value : Option κ)
    (xs : List κ) (hm : Model state xs) (hk : key ∉ xs) :
    Model ⟨setField state.heap field key value,state.head⟩ xs := by
  cases xs with
  | nil => exact hm
  | cons h tail =>
    have hf := some_fresh key h tail hk
    have hfr : some key ∉ some h :: (tail.map some).reverse := by
      simpa only [List.mem_cons,List.mem_reverse] using hf
    change state.head = some h ∧
      IndexedLinks.Rep (lift (setField state.heap field key value)) (some h) (tail.map some)
    rw [lift_set]
    refine ⟨hm.1,hm.2.1,?_,?_⟩
    · cases field with
      | next => exact IndexedLinks.path_frame _ _ _ _ _ _ hm.2.2.1 hf
      | prev => exact hm.2.2.1
    · cases field with
      | next => exact hm.2.2.2
      | prev => exact IndexedLinks.path_frame _ _ _ _ _ _ hm.2.2.2 hfr

theorem clear_frame (state : State κ) (xs : List κ) (v : κ) (hm : Model state xs) (hv : v ∉ xs) :
    Model ⟨clearHeap state.heap v,state.head⟩ xs :=
  set_frame _ .prev v none xs (set_frame state .next v none xs hm hv) hv

theorem lift_splice (heap : Heap κ) (v p q : κ)
    (hp : heap.prev v = some p) (hq : heap.next v = some q) :
    lift (spliceHeap heap v) = IndexedLinks.unlinkState (lift heap) (some v) := by
  have hlp : (lift heap).prev (some v) = some p := hp
  have hlq : (lift heap).next (some v) = some q := hq
  simp only [spliceHeap,hp,hq,Option.getD_some,lift_set,IndexedLinks.setField,
    IndexedLinks.unlinkState,hlp,hlq]

theorem lift_append (heap : Heap κ) (h v p : κ) (hp : heap.prev h = some p)
    (hv : v ≠ h) (hvp : v ≠ p) :
    lift (appendHeap heap h v) = IndexedLinks.insertBeforeState (lift heap) (some h) (some v) := by
  have hlp : (lift heap).prev (some h) = some p := hp
  simp only [appendHeap,hp,Option.getD_some,lift_set,IndexedLinks.setField,
    IndexedLinks.insertBeforeState,hlp]
  congr 1
  · exact IndexedLinks.write_comm _ (some v) (some p) (some h) (some v)
      (fun he => hvp (Option.some.inj he))
  · exact IndexedLinks.write_comm _ (some v) (some h) (some p) (some v)
      (fun he => hv (Option.some.inj he))

theorem append_frame_fields (heap : Heap κ) (h v p a : κ) (hp : heap.prev h = some p)
    (hav : a ≠ v) (hap : a ≠ p) (hah : a ≠ h) :
    (appendHeap heap h v).next a = heap.next a ∧ (appendHeap heap h v).prev a = heap.prev a := by
  simp [appendHeap,hp,setField,write,hav,hap,hah]

theorem erase_frame_fields (heap : Heap κ) (v p q a : κ)
    (hp : heap.prev v = some p) (hq : heap.next v = some q)
    (hav : a ≠ v) (hap : a ≠ p) (haq : a ≠ q) :
    (clearHeap (spliceHeap heap v) v).next a = heap.next a ∧
      (clearHeap (spliceHeap heap v) v).prev a = heap.prev a := by
  simp [clearHeap,spliceHeap,hp,hq,setField,write,hav,hap,haq]

end DynamicLexBFS.CircularEdits
