module
public import PaperAffineHash

@[expose] public section

namespace DynamicLexBFS.PaperLinearCursor
open PaperAffineHash

structure Cursor where
  bits : Nat
  split : Nat
  deriving DecidableEq

def Valid (c : Cursor) : Prop := c.split<2^c.bits
def capacity (c : Cursor) : Nat := 2^c.bits+c.split

def grow (c : Cursor) : Cursor :=
  if c.split+1=2^c.bits then ⟨c.bits+1,0⟩ else ⟨c.bits,c.split+1⟩

def shrink (c : Cursor) : Cursor :=
  if c.split=0 then ⟨c.bits-1,2^(c.bits-1)-1⟩ else ⟨c.bits,c.split-1⟩

def route {width : Nat} (c : Cursor) (seed : Seed width) (key : Nat) : Nat :=
  if hashPrefix c.bits seed key<c.split then 2^(c.bits+1)+hashPrefix (c.bits+1) seed key
  else 2^c.bits+hashPrefix c.bits seed key

theorem capacity_positive (c : Cursor) : 0<capacity c := by
  have hp := Nat.two_pow_pos c.bits
  unfold capacity; omega

theorem valid_grow (c : Cursor) (hc : Valid c) : Valid (grow c) := by
  unfold grow
  split
  · exact Nat.two_pow_pos _
  · dsimp only [Valid]; unfold Valid at hc; omega

theorem capacity_grow (c : Cursor) : capacity (grow c)=capacity c+1 := by
  unfold grow capacity
  split <;> simp only [Nat.pow_succ] <;> omega

theorem valid_shrink (c : Cursor) (hc : Valid c) : Valid (shrink c) := by
  unfold shrink
  split
  · exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  · dsimp only [Valid]; unfold Valid at hc; omega

theorem capacity_shrink (c : Cursor) (_hc : Valid c) (hn : 1<capacity c) :
    capacity (shrink c)+1=capacity c := by
  unfold shrink
  split
  · have hb : 0<c.bits := by
      by_cases h : 0<c.bits
      · exact h
      · have he : c.bits=0 := by omega
        simp only [capacity,he,Nat.pow_zero] at hn
        omega
    have he : 2^c.bits=2^(c.bits-1)*2 := by
      rw [←Nat.pow_succ]
      congr 1
      omega
    simp only [capacity]
    rw [he]
    have hp := Nat.two_pow_pos (c.bits-1)
    omega
  · simp only [capacity]; omega

theorem grow_shrink (c : Cursor) (hc : Valid c) (hn : 1<capacity c) : grow (shrink c)=c := by
  rcases c with ⟨b,p⟩
  unfold Valid at hc
  unfold capacity at hn
  dsimp only at hc hn
  by_cases hp : p=0
  · subst p
    have hb : 0<b := by
      by_cases h : 0<b
      · exact h
      · have he : b=0 := by omega
        subst b
        simp at hn
    have hpow := Nat.two_pow_pos (b-1)
    have he : b-1+1=b := by omega
    simp [shrink,grow,he,show 2^(b-1)-1+1=2^(b-1) by omega]
  · have he : ¬(p=2^b) := by omega
    simp [shrink,grow,hp,he,show p-1+1=p by omega]

theorem route_range {width : Nat} (c : Cursor) (hc : Valid c) (hb : c.bits+1≤width)
    (seed : Seed width) (key : Nat) : capacity c≤route c seed key ∧ route c seed key<2*capacity c := by
  have hlo := prefix_range c.bits (by omega) seed key
  have hhi := prefix_range (c.bits+1) hb seed key
  have hrel := prefix_succ c.bits hb seed key
  have hmod := Nat.mod_add_div (hashPrefix (c.bits+1) seed key) 2
  have hsmall := Nat.mod_lt (hashPrefix (c.bits+1) seed key) (by decide : 0<2)
  unfold route capacity Valid at *
  simp only [Nat.pow_succ] at *
  split <;> omega

theorem grow_route {width : Nat} (c : Cursor) (hc : Valid c) (hb : c.bits+2≤width)
    (seed : Seed width) (key : Nat) :
    route (grow c) seed key=
      if route c seed key=capacity c then
        if hashPrefix (c.bits+1) seed key%2=0 then 2*capacity c else 2*capacity c+1
      else route c seed key := by
  have hlo := prefix_range c.bits (by omega) seed key
  have hrel := prefix_succ c.bits (by omega) seed key
  have hmod := Nat.mod_add_div (hashPrefix (c.bits+1) seed key) 2
  have hsmall := Nat.mod_lt (hashPrefix (c.bits+1) seed key) (by decide : 0<2)
  unfold grow
  split <;> unfold route capacity Valid at * <;> simp only [Nat.pow_succ] at * <;>
    repeat (first | split | omega)

theorem pivot_bucket {width : Nat} (c : Cursor) (hc : Valid c) (hb : c.bits+1≤width)
    (seed : Seed width) (key : Nat) : route c seed key=capacity c ↔ hashPrefix c.bits seed key=c.split := by
  have hrel := prefix_succ c.bits hb seed key
  have hmod := Nat.mod_add_div (hashPrefix (c.bits+1) seed key) 2
  have hsmall := Nat.mod_lt (hashPrefix (c.bits+1) seed key) (by decide : 0<2)
  unfold route capacity Valid at *
  simp only [Nat.pow_succ] at *
  split <;> omega

theorem shrink_bits (c : Cursor) : (shrink c).bits≤c.bits := by
  unfold shrink
  split <;> simp only <;> omega

end DynamicLexBFS.PaperLinearCursor
