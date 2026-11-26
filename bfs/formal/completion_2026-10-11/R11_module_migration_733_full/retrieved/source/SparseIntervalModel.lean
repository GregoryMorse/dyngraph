module
public import SparseIntervalAccounting
public import SparseIntervalViews
public import IndexedSplit

@[expose] public section


set_option autoImplicit false

/-! The free-range model includes the actual intrusive list and reverse
endpoint index. The sentinel's reverse link is ghost data: the pool never
reads it and therefore needs no runtime traversal to obtain a tail.
Operation preservation and program refinement remain separate obligations. -/
namespace DynamicLexBFS.SparseIntervalModel
open SparseIntervalPool

def lift (state : State) (tail : Nat) : IndexedLinks.Heap Nat :=
  ⟨fun key => if key=0 then state.first else ((state.ranges key).map Range.following).getD 0,
   fun key => if key=0 then tail else ((state.ranges key).map Range.previous).getD 0⟩

def Links (state : State) (starts : List Nat) : Prop :=
  IndexedLinks.Rep (lift state (IndexedLinks.last 0 starts)) 0 starts

def Endpoints (state : State) (starts : List Nat) : Prop :=
  ∀ upper start, state.ends upper=some start ↔
    ∃ range, start∈starts ∧ state.ranges start=some range ∧ range.upper=upper

structure Model (state : State) (live starts : List Nat) : Prop where
  partition : SparseIntervalAccounting.Partition state live starts
  links : Links state starts
  endpoints : Endpoints state starts

theorem empty_lift : lift empty 0=IndexedLinks.empty 0 := by
  have hn : (lift empty 0).next=(IndexedLinks.empty 0).next := by
    funext key; simp [lift,empty,IndexedLinks.empty]
  have hp : (lift empty 0).prev=(IndexedLinks.empty 0).prev := by
    funext key; simp [lift,empty,IndexedLinks.empty]
  change (⟨(lift empty 0).next,(lift empty 0).prev⟩ : IndexedLinks.Heap Nat)=
    ⟨(IndexedLinks.empty 0).next,(IndexedLinks.empty 0).prev⟩
  rw [hn,hp]

theorem empty_links : Links empty [] := by
  change IndexedLinks.Rep (lift empty 0) 0 []
  rw [empty_lift]
  exact IndexedLinks.empty_rep 0

theorem empty_endpoints : Endpoints empty [] := by
  intro upper start
  constructor
  · intro h
    change none=some start at h
    cases h
  · intro h
    obtain ⟨range,hs,_,_⟩ := h
    exact False.elim (List.not_mem_nil hs)

theorem empty_model : Model empty [] [] :=
  ⟨SparseIntervalAccounting.empty_partition,empty_links,empty_endpoints⟩

theorem first_eq (state : State) (starts : List Nat) (hl : Links state starts) :
    state.first=starts.headD 0 := by
  have hp := IndexedLinks.path_first (lift state (IndexedLinks.last 0 starts)).next 0 0 starts hl.2.1
  simpa only [lift,ite_true] using hp

theorem member_bound (state : State) (live starts : List Nat) (hm : Model state live starts)
    (key : Nat) (hk : key∈0::starts) : key≤state.capacity := by
  rcases List.mem_cons.mp hk with he | hs
  · subst key; exact Nat.zero_le _
  · obtain ⟨range,_,_,hl,hu⟩ := hm.partition.rangeBounds key hs
    exact Nat.le_trans hl hu

theorem head_bound (state : State) (live starts : List Nat) (hm : Model state live starts) :
    state.first≤state.capacity := by
  rw [first_eq state starts hm.links]
  exact member_bound state live starts hm _ (IndexedLinks.head_member 0 starts)

theorem range_links_bound (state : State) (live starts : List Nat)
    (hm : Model state live starts) (key : Nat) (range : Range)
    (hk : key∈starts) (hr : state.ranges key=some range) :
    range.previous≤state.capacity ∧ range.following≤state.capacity := by
  obtain ⟨pre,post,horder⟩ := IndexedSplit.member_split key starts hk
  have hl : IndexedLinks.Rep (lift state (IndexedLinks.last 0 starts)) 0 (pre++key::post) := by
    rw [←horder]
    exact hm.links
  have hb := IndexedLinks.link_members (lift state (IndexedLinks.last 0 starts)) 0 key pre post hl
  obtain ⟨node,_,hp,_,_⟩ := hm.partition.rangeBounds key hk
  have hn : key≠0 := by omega
  simp only [lift,ite_eq_right hn,hr,Option.map_some,Option.getD_some] at hb
  rw [←horder] at hb
  exact ⟨member_bound state live starts hm _ hb.1,member_bound state live starts hm _ hb.2⟩

theorem endpoint_bound (state : State) (live starts : List Nat) (hm : Model state live starts)
    (upper start : Nat) (he : state.ends upper=some start) :
    1≤upper ∧ upper≤state.capacity ∧ 1≤start ∧ start≤upper := by
  obtain ⟨node,hs,hr,hu⟩ := (hm.endpoints upper start).mp he
  obtain ⟨range,hlookup,hpositive,hspan,hcap⟩ := hm.partition.rangeBounds start hs
  have hid : node=range := Option.some.inj (hr.symm.trans hlookup)
  rw [←hid] at hspan hcap
  omega

end DynamicLexBFS.SparseIntervalModel
