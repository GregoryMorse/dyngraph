module
public import IndexedLinks

@[expose] public section

/-! Optional node links and an optional circular-list head. Node handles are
independent of vertex values and list owners. The first actual node serves
as the distinguished address only in the representation proof; executable
operations allocate no sentinel. Allocation and handle indices are separate. -/
namespace DynamicLexBFS.CircularStore
variable {κ : Type} [DecidableEq κ]

structure Heap (κ : Type) where
  next : κ → Option κ
  prev : κ → Option κ

structure State (κ : Type) where
  heap : Heap κ
  head : Option κ

def write (f : κ → Option κ) (key : κ) (value : Option κ) : κ → Option κ :=
  fun v => if v = key then value else f v

def readField (heap : Heap κ) : IndexedLinks.Field → κ → Option κ
  | .next => heap.next
  | .prev => heap.prev

def setField (heap : Heap κ) : IndexedLinks.Field → κ → Option κ → Heap κ
  | .next, key, value => ⟨write heap.next key value,heap.prev⟩
  | .prev, key, value => ⟨heap.next,write heap.prev key value⟩

def lift (heap : Heap κ) : IndexedLinks.Heap (Option κ) :=
  ⟨fun p => p.bind heap.next,fun p => p.bind heap.prev⟩

def Model (state : State κ) : List κ → Prop
  | [] => state.head = none
  | h :: tail => state.head = some h ∧
      IndexedLinks.Rep (lift state.heap) (some h) (tail.map some)

def empty : State κ := ⟨⟨fun _ => none,fun _ => none⟩,none⟩

omit [DecidableEq κ] in
theorem empty_model : Model (empty : State κ) [] := rfl

theorem lift_set (heap : Heap κ) (field : IndexedLinks.Field) (key : κ) (value : Option κ) :
    lift (setField heap field key value) =
      IndexedLinks.setField (lift heap) field (some key) value := by
  cases field <;> simp only [lift,setField,IndexedLinks.setField] <;>
    congr 1 <;> funext p <;> cases p <;> simp [write,IndexedLinks.write]

omit [DecidableEq κ] in
theorem lift_injective (left right : Heap κ) (he : lift left = lift right) : left = right := by
  have hn : left.next = right.next := by
    funext v
    exact congrArg (fun h : IndexedLinks.Heap (Option κ) => h.next (some v)) he
  have hp : left.prev = right.prev := by
    funext v
    exact congrArg (fun h : IndexedLinks.Heap (Option κ) => h.prev (some v)) he
  cases left
  cases right
  simp_all

omit [DecidableEq κ] in
theorem last_some (h : κ) (xs : List κ) :
    IndexedLinks.last (some h) (xs.map some) = some (IndexedLinks.last h xs) := by
  induction xs generalizing h with
  | nil => rfl
  | cons v vs ih => exact ih v

omit [DecidableEq κ] in
theorem head_some (h : κ) (xs : List κ) :
    (xs.map some).headD (some h) = some (xs.headD h) := by
  cases xs <;> rfl

omit [DecidableEq κ] in
theorem model_nodup (state : State κ) (xs : List κ) (hm : Model state xs) : xs.Nodup := by
  cases xs with
  | nil => exact List.nodup_nil
  | cons h tail =>
    exact List.Pairwise.of_map some (fun _ _ hne he => hne (congrArg some he)) hm.2.1

omit [DecidableEq κ] in
theorem model_head (state : State κ) (xs : List κ) (hm : Model state xs) : state.head = xs.head? := by
  cases xs with
  | nil => exact hm
  | cons h tail => exact hm.1

omit [DecidableEq κ] in
theorem head_links (state : State κ) (h : κ) (tail : List κ) (hm : Model state (h :: tail)) :
    state.heap.prev h = some (IndexedLinks.last h tail) ∧
      state.heap.next h = some (tail.headD h) := by
  have hp := IndexedLinks.links_gap (lift state.heap) (some h) (tail.map some) []
    (by simpa only [List.append_nil] using hm.2)
  have hn := IndexedLinks.path_first (lift state.heap).next (some h) (some h) (tail.map some) hm.2.2.1
  exact ⟨by simpa only [List.headD_nil,lift,Option.bind_some,last_some] using hp.1,
    by simpa only [lift,Option.bind_some,head_some] using hn⟩

omit [DecidableEq κ] in
theorem member_links (state : State κ) (h v : κ) (pre post : List κ)
    (hm : Model state (h :: (pre ++ v :: post))) :
    state.heap.prev v = some (IndexedLinks.last h pre) ∧
      state.heap.next v = some (post.headD h) := by
  have hl := IndexedLinks.links_at (lift state.heap) (some h) (some v) (pre.map some) (post.map some)
    (by simpa only [List.map_append,List.map_cons] using hm.2)
  simpa only [lift,Option.bind_some,last_some,head_some] using hl

omit [DecidableEq κ] in
theorem rotate_rep (heap : IndexedLinks.Heap κ) (h a : κ) (tail : List κ)
    (hm : IndexedLinks.Rep heap h (a :: tail)) : IndexedLinks.Rep heap a (tail ++ [h]) := by
  have hnext : IndexedLinks.Path heap.next a tail h := hm.2.1.2
  have hprev : IndexedLinks.Path heap.prev h tail.reverse a ∧
      IndexedLinks.Path heap.prev (IndexedLinks.last h tail.reverse) [a] h := by
    exact (IndexedLinks.path_append heap.prev h h tail.reverse [a]).mp
      (by simpa only [List.reverse_cons] using hm.2.2)
  have haprev : heap.prev a = h := hprev.2.2
  have hn : (a :: (tail ++ [h])).Nodup := by
    have hh := List.nodup_cons.mp hm.1
    have ha := List.nodup_cons.mp hh.2
    have hah : a ≠ h := fun he => hh.1 (by simp [← he])
    refine List.nodup_cons.mpr ⟨by simpa only [List.mem_append,List.mem_singleton,not_or] using
      (show a ∉ tail ∧ a ≠ h from ⟨ha.1,hah⟩),?_⟩
    refine List.nodup_append.mpr ⟨ha.2,by simp,?_⟩
    intro v hv w hw he
    have hwh : w = h := List.mem_singleton.mp hw
    exact hh.1 (List.mem_cons_of_mem a ((he.trans hwh) ▸ hv))
  refine ⟨hn,?_,?_⟩
  · apply (IndexedLinks.path_append heap.next a a tail [h]).mpr
    exact ⟨hnext,IndexedLinks.path_last heap.next a h tail hnext,hm.2.1.1⟩
  · simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append,IndexedLinks.Path] using
      (show heap.prev a = h ∧ IndexedLinks.Path heap.prev h tail.reverse a from ⟨haprev,hprev.1⟩)

end DynamicLexBFS.CircularStore
