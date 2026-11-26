module
public import SparseGeometry

@[expose] public section


set_option autoImplicit false

/-! Coverage, separation, and uniqueness are consequences of the exact
range partition, not additional allocator assumptions. -/
namespace DynamicLexBFS.SparseGeometryFacts
open SparseGeometry

theorem covered_free (capacity : Nat) (reserved : Nat → Bool) (upper : Nat → Option Nat)
    (live starts : List Nat) (hm : Model capacity reserved upper live starts)
    (start high query : Nat) (hs : start∈starts) (hu : upper start=some high)
    (hl : start≤query) (hh : query≤high) : reserved query=false := by
  obtain ⟨oldHigh,hold,hpositive,_,hcapacity⟩ := hm.rangeBounds start hs
  have he : oldHigh=high := Option.some.inj (hold.symm.trans hu)
  rw [he] at hcapacity
  exact (hm.covers query (Nat.le_trans hpositive hl) (Nat.le_trans hh hcapacity)).mpr
    ⟨start,hs,high,hu,hl,hh⟩

theorem separated (capacity : Nat) (reserved : Nat → Bool) (upper : Nat → Option Nat)
    (live starts : List Nat) (hm : Model capacity reserved upper live starts)
    (left right lowHigh highHigh : Nat) (hl : left∈starts) (hr : right∈starts)
    (hleft : upper left=some lowHigh) (hright : upper right=some highHigh) (hne : left≠right) :
    lowHigh+1<right ∨ highHigh+1<left := by
  by_cases ho : left<right
  · exact Or.inl (hm.separation left hl right hr lowHigh highHigh hleft hright ho)
  · have hreverse : right<left := by omega
    exact Or.inr (hm.separation right hr left hl highHigh lowHigh hright hleft hreverse)

theorem overlap_unique (capacity : Nat) (reserved : Nat → Bool) (upper : Nat → Option Nat)
    (live starts : List Nat) (hm : Model capacity reserved upper live starts)
    (left right lowHigh highHigh query : Nat) (hl : left∈starts) (hr : right∈starts)
    (hleft : upper left=some lowHigh) (hright : upper right=some highHigh)
    (hll : left≤query) (hlh : query≤lowHigh) (hrl : right≤query) (hrh : query≤highHigh) :
    left=right := by
  by_cases he : left=right
  · exact he
  · rcases separated capacity reserved upper live starts hm left right lowHigh highHigh
      hl hr hleft hright he with h | h <;> omega

end DynamicLexBFS.SparseGeometryFacts
