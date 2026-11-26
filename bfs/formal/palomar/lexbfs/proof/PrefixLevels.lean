module
public import RankUpdate
public import ActualDistances

@[expose] public section

/-! Retained parents and actual shortest distances on a common valid
prefix. The changed arc has its head outside that prefix; no equality of
old and new levels is assumed. -/
namespace DynamicLexBFS.PrefixLevels
open Completion Relabel ActualDistances
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem position_append_left (pre tail : List α) (r : α) (i : Nat) (hi : i < pre.length) :
    position (pre ++ tail) r i = position pre r i := by
  simp only [position,List.getD_eq_getElem?_getD,List.getElem?_append_left hi]

omit [DecidableEq α] in
theorem root_zero (E : α → α → Bool) (r : α) (order : List α) (d : α → Nat)
    (hr : r ∈ order) (hd : ShortestOn E r order d) : d r = 0 := by
  have hh := (hd r hr).2 0 Metric.Walk.root
  omega

theorem first_prefix_of_parent (E : α → α → Bool) (r v p : α) (pre tail : List α)
    (hf : ParentState.first E r (pre ++ tail) v = some p) (hp : p ∈ pre) :
    ParentState.first E r pre v = some p := by
  have hv : v ≠ r := by intro he; simp [ParentState.first,he] at hf
  have hh := ParentState.retain_find (fun q => E q v) pre tail
  have hfind : (pre ++ tail).find? (fun q => E q v) = some p := by
    simpa only [ParentState.first,ite_eq_right hv] using hf
  rw [hfind] at hh
  simpa [ParentState.first,hv,ParentState.retain,hp] using hh.symm

theorem first_prefix (E : α → α → Bool) (r : α) (V pre tail : List α)
    (ho : RootedOrder E r V (pre ++ tail)) (v : α) (hv : v ∈ pre) :
    ParentState.first E r (pre ++ tail) v = ParentState.first E r pre v := by
  by_cases hvr : v = r
  · simp [ParentState.first,hvr]
  · obtain ⟨i,hi,hiv⟩ := position_exists pre r v hv
    have hfull : i < (pre ++ tail).length := by simp only [List.length_append]; omega
    have hpos : position (pre ++ tail) r i = v := (position_append_left pre tail r i hi).trans hiv
    have hi0 : 0 < i := by
      by_cases he : i = 0
      · subst i
        exact False.elim (hvr (hpos.symm.trans (Metric.root_position E r V _ ho)))
      · omega
    obtain ⟨p,hp,hf,_⟩ := ParentState.first_parent_before E r V (pre ++ tail) ho i hi0 hfull
    have hpre : p ∈ pre := by
      have hh := List.take_subset_take_left (pre ++ tail) (show i ≤ pre.length by omega) hp
      simpa using hh
    rw [hpos] at hf
    exact hf.trans (first_prefix_of_parent E r v p pre tail hf hpre).symm

theorem common_prefix_parents (E F : α → α → Bool) (r : α) (V pre oldTail newTail : List α)
    (hold : RootedOrder E r V (pre ++ oldTail)) (hnew : RootedOrder F r V (pre ++ newTail))
    (hcolumns : ∀ v ∈ pre, ∀ p, E p v = F p v) (v : α) (hv : v ∈ pre) :
    ParentState.first E r (pre ++ oldTail) v = ParentState.first F r (pre ++ newTail) v := by
  rw [first_prefix E r V pre oldTail hold v hv,first_prefix F r V pre newTail hnew v hv]
  have he : (fun p => E p v) = (fun p => F p v) := funext (hcolumns v hv)
  simp only [ParentState.first,he]

theorem common_prefix_levels (E F : α → α → Bool) (r : α) (V pre oldTail newTail : List α)
    (hr : r ∈ V) (hn : V.Nodup)
    (hold : RootedOrder E r V (pre ++ oldTail)) (hnew : RootedOrder F r V (pre ++ newTail))
    (hcolumns : ∀ v ∈ pre, ∀ p, E p v = F p v) (a b : α → Nat)
    (ha : ShortestOn E r (pre ++ oldTail) a) (hb : ShortestOn F r (pre ++ newTail) b) :
    ∀ v ∈ pre, a v = b v := by
  have ha0 := root_zero E r (pre ++ oldTail) a ((hold.2.2.1 r).mp .root) ha
  have hb0 := root_zero F r (pre ++ newTail) b ((hnew.2.2.1 r).mp .root) hb
  have hmain : ∀ i, i < pre.length → a (position pre r i) = b (position pre r i) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      let v := position pre r i
      have hv : v ∈ pre := position_mem pre r i hi
      by_cases hvr : v = r
      · change a v = b v
        rw [hvr,ha0,hb0]
      · have hfull : i < (pre ++ oldTail).length := by simp only [List.length_append]; omega
        have hpos : position (pre ++ oldTail) r i = v := position_append_left pre oldTail r i hi
        have hi0 : 0 < i := by
          by_cases he : i = 0
          · subst i
            exact False.elim (hvr (hpos.symm.trans (Metric.root_position E r V _ hold)))
          · omega
        obtain ⟨p,hp,hf,_⟩ := ParentState.first_parent_before E r V (pre ++ oldTail) hold i hi0 hfull
        rw [hpos] at hf
        obtain ⟨j,hj,hjp⟩ := position_exists ((pre ++ oldTail).take i) r p hp
        have hji : j < i := by simp only [List.length_take] at hj; omega
        have hjpre : j < pre.length := by omega
        have hposFull : position (pre ++ oldTail) r j = p := by
          simpa only [position,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hji] using hjp
        have hposPre : position pre r j = p := (position_append_left pre oldTail r j hjpre).symm.trans hposFull
        have heParent : a p = b p := by
          rw [← hposPre]
          exact ih j hji hjpre
        obtain ⟨u,hu,hau⟩ := parent_distance E r V (pre ++ oldTail) a hr hn hold ha v
          (List.mem_append_left _ hv) hvr
        have hup : u = p := Option.some.inj (hu.symm.trans hf)
        subst u
        obtain ⟨q,hq,hbq⟩ := parent_distance F r V (pre ++ newTail) b hr hn hnew hb v
          (List.mem_append_left _ hv) hvr
        have hsame := common_prefix_parents E F r V pre oldTail newTail hold hnew hcolumns v hv
        have hqp : q = p := Option.some.inj (hq.symm.trans (hsame.symm.trans hf))
        subst q
        change a v = b v
        omega
  intro v hv
  obtain ⟨i,hi,hiv⟩ := position_exists pre r v hv
  rw [← hiv]
  exact hmain i hi

theorem update_prefix_parents (ins : Bool) (E : α → α → Bool) (r x y : α)
    (V pre oldTail newTail : List α) (hy : y ∉ pre)
    (hold : RootedOrder E r V (pre ++ oldTail))
    (hnew : RootedOrder (Dynamic.update ins E x y) r V (pre ++ newTail)) :
    ∀ v ∈ pre, ParentState.first E r (pre ++ oldTail) v =
      ParentState.first (Dynamic.update ins E x y) r (pre ++ newTail) v := by
  apply common_prefix_parents E (Dynamic.update ins E x y) r V pre oldTail newTail hold hnew
  intro v hv p
  have hne : v ≠ y := by intro he; subst v; exact hy hv
  exact (congrFun (ParentState.unchanged_head ins E x y v hne) p).symm

theorem update_prefix_levels (ins : Bool) (E : α → α → Bool) (r x y : α)
    (V pre oldTail newTail : List α) (hy : y ∉ pre) (hr : r ∈ V) (hn : V.Nodup)
    (hold : RootedOrder E r V (pre ++ oldTail))
    (hnew : RootedOrder (Dynamic.update ins E x y) r V (pre ++ newTail)) (a b : α → Nat)
    (ha : ShortestOn E r (pre ++ oldTail) a)
    (hb : ShortestOn (Dynamic.update ins E x y) r (pre ++ newTail) b) :
    ∀ v ∈ pre, a v = b v := by
  apply common_prefix_levels E (Dynamic.update ins E x y) r V pre oldTail newTail hr hn hold hnew
    ?_ a b ha hb
  intro v hv p
  have hne : v ≠ y := by intro he; subst v; exact hy hv
  exact (congrFun (ParentState.unchanged_head ins E x y v hne) p).symm

end DynamicLexBFS.PrefixLevels
