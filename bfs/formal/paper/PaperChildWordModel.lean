module
public import PaperWordStore
public import PaperChildIndex

@[expose] public section

/-! A flat finite representation of the child-index surface. Tags 0,1,2
denote child entries, row heads and row counts. Heap links/payloads are framed
by these source operations, not represented as function-valued word payloads.
This local relation is not a whole-state space or address theorem. -/
namespace DynamicLexBFS.PaperChildWordModel
open PaperWordKeys PaperWordStore

structure Rep (bits : Nat) (store : Nat → Option Nat) (state : CircularIndex.State Nat Nat) : Prop where
  index : ∀ p v,p<2^bits → v<2^bits → store (pack bits 0 p v)=state.index p v
  head : ∀ p,p<2^bits → store (pack bits 1 p 0)=state.nodes.heads p
  count : ∀ p,p<2^bits → (store (pack bits 2 p 0)).getD 0=state.counts p

def indexed (state : CircularIndex.State Nat Nat) (p v : Nat) (handle : Option Nat) : CircularIndex.State Nat Nat :=
  {state with index := (PaperChildIndex.putIndex state.index p v handle).value}

theorem put_rep (bits : Nat) (store : Nat → Option Nat) (state : CircularIndex.State Nat Nat)
    (p v : Nat) (handle : Option Nat) (hm : Rep bits store state) (hp : p<2^bits) (hv : v<2^bits) :
    Rep bits (update store (pack bits 0 p v) handle) (indexed state p v handle) := by
  refine ⟨?_,?_,?_⟩
  · intro q u hq hu
    simp only [update,pack_eq_iff bits 0 q u 0 p v hq hu hp hv,true_and]
    change (if q=p ∧ u=v then handle else store (pack bits 0 q u))=
      CircularIndex.putIndex state.index p v handle q u
    rw [hm.index q u hq hu]
    by_cases hqp : q=p <;> by_cases huv : u=v <;> simp [CircularIndex.putIndex,CircularIndex.put,hqp,huv]
  · intro q hq
    rw [update_other store (pack bits 0 p v) handle (pack bits 1 q 0)
      (pack_tag_ne bits 1 q 0 0 p v hq (Nat.two_pow_pos bits) hp hv (by decide))]
    exact hm.head q hq
  · intro q hq
    rw [update_other store (pack bits 0 p v) handle (pack bits 2 q 0)
      (pack_tag_ne bits 2 q 0 0 p v hq (Nat.two_pow_pos bits) hp hv (by decide))]
    exact hm.count q hq

def initialized (bits : Nat) (store : Nat → Option Nat) (p : Nat) : Nat → Option Nat :=
  update (update store (pack bits 1 p 0) none) (pack bits 2 p 0) (some 0)

theorem init_rep (bits : Nat) (store : Nat → Option Nat) (state : CircularIndex.State Nat Nat)
    (p : Nat) (hm : Rep bits store state) (hp : p<2^bits)
    (he : ∀ v,v<2^bits → state.index p v=none) :
    Rep bits (initialized bits store p) (PaperChildIndex.initOwner state p).value := by
  refine ⟨?_,?_,?_⟩
  · intro q v hq hv
    rw [initialized,update_other _ (pack bits 2 p 0) (some 0) (pack bits 0 q v)
      (pack_tag_ne bits 0 q v 2 p 0 hq hv hp (Nat.two_pow_pos bits) (by decide)),
      update_other store (pack bits 1 p 0) none (pack bits 0 q v)
      (pack_tag_ne bits 0 q v 1 p 0 hq hv hp (Nat.two_pow_pos bits) (by decide))]
    change store (pack bits 0 q v)=CircularIndex.put state.index p (fun _ => none) q v
    rw [hm.index q v hq hv]
    by_cases hqp : q=p
    · subst q;simp only [CircularIndex.put,ite_true,he v hv]
    · simp only [CircularIndex.put,hqp,ite_false]
  · intro q hq
    rw [initialized,update_other _ (pack bits 2 p 0) (some 0) (pack bits 1 q 0)
      (pack_tag_ne bits 1 q 0 2 p 0 hq (Nat.two_pow_pos bits) hp (Nat.two_pow_pos bits) (by decide))]
    change update store (pack bits 1 p 0) none (pack bits 1 q 0)=CircularIndex.put state.nodes.heads p none q
    by_cases hqp : q=p
    · subst q;simp only [update,ite_true,CircularIndex.put]
    · have hn : pack bits 1 q 0≠pack bits 1 p 0 := by
        intro heq;exact hqp (pack_injective bits 1 q 0 1 p 0 hq (Nat.two_pow_pos bits) hp (Nat.two_pow_pos bits) heq).2.1
      rw [update_other store (pack bits 1 p 0) none (pack bits 1 q 0) hn,CircularIndex.put,ite_eq_right hqp]
      exact hm.head q hq
  · intro q hq
    change (initialized bits store p (pack bits 2 q 0)).getD 0=CircularIndex.put state.counts p 0 q
    by_cases hqp : q=p
    · subst q;simp only [initialized,update,ite_true,Option.getD_some,CircularIndex.put]
    · have hn : pack bits 2 q 0≠pack bits 2 p 0 := by
        intro heq;exact hqp (pack_injective bits 2 q 0 2 p 0 hq (Nat.two_pow_pos bits) hp (Nat.two_pow_pos bits) heq).2.1
      rw [initialized,update_other _ (pack bits 2 p 0) (some 0) (pack bits 2 q 0) hn,
        update_other store (pack bits 1 p 0) none (pack bits 2 q 0)
        (pack_tag_ne bits 2 q 0 1 p 0 hq (Nat.two_pow_pos bits) hp (Nat.two_pow_pos bits) (by decide)),
        CircularIndex.put,ite_eq_right hqp]
      exact hm.count q hq

theorem empty_owner (state : CircularIndex.State Nat Nat) (heap : OwnedChildLists.Heap Nat)
    (parents : Nat → Option Nat) (hr : CircularRelation.Related state heap)
    (ho : CircularOwnership.Owns state.index parents) (p : Nat) (hp : ∀ v,parents v≠some p) :
    (∀ v,state.index p v=none) ∧ (PaperChildIndex.initOwner state p).value=state := by
  obtain ⟨rows,hm,_⟩ := hr
  have hi : ∀ v,state.index p v=none := fun v => CircularOwnership.none_at state.index parents ho p v (hp v)
  exact ⟨hi,CircularIndexInit.init_identity state rows hm p (CircularIndexInit.empty_row state rows hm p hi)⟩

end DynamicLexBFS.PaperChildWordModel
