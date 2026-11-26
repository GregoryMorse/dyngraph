module
public import CycleStockModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem stock_observe_zero : stockObserve 0=cZero := by
  funext observe
  simp [stockObserve,cZero]

theorem stock_observe_atom (word : List Nat) (coefficient : Rat) :
    stockObserve (stockAtom word coefficient)=fun observe => coefficient*observe word := by
  funext observe
  simp [stockObserve,stockAtom]

theorem stock_observe_add (first second : CycleStock) (observe : List Nat → Rat) :
    stockObserve (first+second) observe=stockObserve first observe+stockObserve second observe := by
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

def stockObservationHom (observe : List Nat → Rat) : CycleStock →+ Rat where
  toFun := fun stock => stockObserve stock observe
  map_zero' := by simp [stockObserve]
  map_add' := fun first second => stock_observe_add first second observe

theorem stock_observe_sum {A : Type} (input : A →₀ Rat)
    (term : A → Rat → CycleStock) (observe : List Nat → Rat) :
    stockObserve (input.sum term) observe=input.sum (fun a coefficient => stockObserve (term a coefficient) observe) := by
  exact map_sum (stockObservationHom observe) _ _

theorem stock_observe_list_sum (stocks : List CycleStock) (observe : List Nat → Rat) :
    stockObserve stocks.sum observe=(stocks.map (fun stock => stockObserve stock observe)).sum := by
  exact map_list_sum (stockObservationHom observe) _

theorem stock_observe_cut (bound : Nat) (stock : CycleStock) :
    stockObserve (stockCut bound stock)=
      fun observe => stockObserve stock (fun word => if word.sum≤bound then observe word else 0) := by
  funext observe
  rw [stockCut,stock_observe_sum]
  apply Finset.sum_congr rfl
  intro word member
  dsimp only
  split_ifs <;> simp [stock_observe_atom,stock_observe_zero,cZero]

theorem stock_observe_raw_scale (scalar : Rat) (stock : CycleStock) (observe : List Nat → Rat) :
    stockObserve (stockRawScale scalar stock) observe=scalar*stockObserve stock observe := by
  rw [stockRawScale,stock_observe_sum]
  simp only [stock_observe_atom]
  unfold stockObserve Finsupp.sum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro word member
  exact mul_assoc _ _ _

theorem stock_observe_scale (bound : Nat) (scalar : Rat) (stock : CycleStock) :
    stockObserve (stockScale bound scalar stock)=cScale bound scalar (stockObserve stock) := by
  funext observe
  rw [stockScale,stock_observe_raw_scale,stock_observe_cut]
  rfl

theorem stock_observe_mul (bound : Nat) (left right : CycleStock) :
    stockObserve (stockMul bound left right)=cMul bound (stockObserve left) (stockObserve right) := by
  funext observe
  rw [stockMul,stock_observe_sum]
  simp only [stock_observe_sum]
  change left.sum (fun p a => right.sum (fun q b =>
      stockObserve (if p.sum+q.sum≤bound then stockAtom (sortedMassList (p++q)) (a*b) else 0) observe)) =
    left.sum (fun p a => a*right.sum (fun q b => b*(if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0)))
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro p memberP
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q memberQ
  split_ifs <;> simp [stock_observe_atom,stock_observe_zero,cZero,mul_assoc]

theorem stock_observe_coefficient (stock : CycleStock) (word : List Nat) :
    stockObserve stock (fun target => if target=word then 1 else 0)=stock word := by
  unfold stockObserve Finsupp.sum
  rw [Finset.sum_eq_single word]
  · simp
  · intro other member different
    simp [different]
  · intro absent
    have zero : stock word=0 := Finsupp.notMem_support_iff.mp absent
    simp [zero]

/-- All observations determine the actual finite coefficients, so the
representation change cannot silently identify two different tables. -/
theorem stock_observe_injective : Function.Injective stockObserve := by
  intro first second equal
  ext word
  have observed := congrFun equal (fun target => if target=word then 1 else 0)
  simpa only [stock_observe_coefficient] using observed

end ReducibleFlow.Statement
