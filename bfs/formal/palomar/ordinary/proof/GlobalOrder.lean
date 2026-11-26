module
public import OrderLinks

@[expose] public section

/-! The complete selected order has its own links, position index and
cached length. Suffix replacement computes its cut position from the old
index and updates only the supplied suffixes, with every scan charged. -/
namespace DynamicLexBFS.GlobalOrder
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  links : OrderLinks.Store α
  position : PositionStore.Store α
  count : Nat

def Model (state : State α) (order : List α) : Prop :=
  OrderLinks.Model state.links order ∧ PrefixVisited.Positions state.position order ∧ state.count = order.length

def create (order : List α) : State α × Nat :=
  let linked := OrderLinks.create order
  let positioned := PositionStore.create order
  let count := order.length
  (⟨linked.1,positioned.1,count⟩,linked.2+positioned.2+count+2)

theorem create_correct_cost (order : List α) (hn : order.Nodup) :
    Model (create order).1 order ∧ (create order).2 = 8*order.length+4 := by
  have hl := OrderLinks.create_correct_cost order hn
  have hp := PositionStore.create_correct_cost order hn
  refine ⟨⟨hl.1,hp.1,rfl⟩,?_⟩
  simp only [create,hl.2,hp.2]
  omega

theorem model_nodup (state : State α) (order : List α) (hm : Model state order) : order.Nodup := by
  exact List.Pairwise.of_map some (fun _ _ hn he => hn (congrArg some he))
    (List.nodup_cons.mp hm.1.1).2

theorem pivot_position (state : State α) (pre post : List α) (pivot : α)
    (hm : Model state (pre ++ pivot :: post)) : state.position pivot = some (pre.length+1) := by
  have hn := model_nodup state (pre ++ pivot :: post) hm
  have hpre : pivot ∉ pre := fun hv => (List.nodup_append.mp hn).2.2 pivot hv pivot (by simp) rfl
  rw [hm.2.1 pivot,ite_eq_left (by simp),List.idxOf_append,ite_eq_right hpre,List.idxOf_cons_self]
  simp

def suffix (state : State α) (pivot : α) : List α × Nat :=
  OrderLinks.suffix state.links pivot (state.count+1)

theorem suffix_correct_cost (state : State α) (pre post : List α) (pivot : α)
    (hm : Model state (pre ++ pivot :: post)) :
    (suffix state pivot).1 = post ∧ (suffix state pivot).2 = 3*post.length+1 := by
  apply OrderLinks.suffix_correct_cost state.links pivot pre post (state.count+1) hm.1
  have hc := hm.2.2
  simp only [List.length_append,List.length_cons] at hc
  omega

def replace (state : State α) (pivot : α) (oldSuffix newSuffix : List α) : State α × Nat :=
  let T := (state.position pivot).getD 0
  let linked := OrderLinks.replace state.links pivot newSuffix
  let positioned := PositionStore.replace state.position T oldSuffix newSuffix
  let count := newSuffix.length
  (⟨linked.1,positioned.1,T+count⟩,linked.2+positioned.2+count+4)

theorem replace_correct_cost (state : State α) (pre oldSuffix newSuffix : List α) (pivot : α)
    (hm : Model state (pre ++ pivot :: oldSuffix)) (hn : (pre ++ pivot :: newSuffix).Nodup) :
    Model (replace state pivot oldSuffix newSuffix).1 (pre ++ pivot :: newSuffix) ∧
      (replace state pivot oldSuffix newSuffix).2 = 2*oldSuffix.length+8*newSuffix.length+8 := by
  have ht := pivot_position state pre oldSuffix pivot hm
  have hl := OrderLinks.replace_correct_cost state.links pivot pre oldSuffix newSuffix hm.1 hn
  have hpos : PrefixVisited.Positions state.position ((pre ++ [pivot]) ++ oldSuffix) := by
    simpa only [List.append_assoc,List.singleton_append] using hm.2.1
  have hold : ((pre ++ [pivot]) ++ oldSuffix).Nodup := by
    simpa only [List.append_assoc,List.singleton_append] using model_nodup state _ hm
  have hnew : ((pre ++ [pivot]) ++ newSuffix).Nodup := by
    simpa only [List.append_assoc,List.singleton_append] using hn
  have hp := PositionStore.replace_correct_cost state.position (pre.length+1) (pre ++ [pivot]) oldSuffix newSuffix
    (by simp) hpos hold hnew
  refine ⟨⟨hl.1,?_,?_⟩,?_⟩
  · simpa only [replace,ht,Option.getD_some,List.append_assoc,List.singleton_append] using hp.1
  · simp only [replace,ht,Option.getD_some,List.length_append,List.length_cons]
    omega
  · simp only [replace,ht,Option.getD_some,hl.2,hp.2]
    omega

end DynamicLexBFS.GlobalOrder
