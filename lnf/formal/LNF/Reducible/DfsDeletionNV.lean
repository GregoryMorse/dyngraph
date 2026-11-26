module

public import LNF.Reducible.DfsDeletionRevFrame
import LNF.Reducible.DfsDeletionPC

public section

/-! I2a (unvisited vertices outside `V0` keep an old stamp outside the stamped window `[c0, ts)`) is
    the one statement the joint induction must deliver.  Here: its definition, its trivial start, and
    its consequence `rev[pre w] = w` for unvisited `w` (the `pre` half of NV). -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

def I2a (c0 : Nat) (V0 : W → Prop) (a : W → Nat) (s : DS W) : Prop :=
  ∀ w, w ∉ s.vis → ¬ V0 w → ¬ (c0 ≤ a w ∧ a w < s.ts)

theorem i2a_start (c0 : Nat) (V0 : W → Prop) (a : W → Nat) (s : DS W) (h : s.ts = c0) :
    I2a c0 V0 a s := by
  intro w _ _ hw
  omega

theorem unvisited_rev (k0 : Nat) (rev0 : Nat → W) (V0 : W → Prop) (a b : W → Nat) (s : DS W)
    (hU : UO a b s) (hB : B0 k0 s) (hF : RF k0 rev0 s) (h0 : ∀ w, rev0 (a w) = w)
    (hI : I2a k0 V0 a s) (w : W) (hw : w ∉ s.vis) (hV : ¬ V0 w) : s.rev (s.pre w) = w := by
  rw [(hU w hw).1]
  have hn := hI w hw hV
  have hlen := hB.len
  rw [hF (a w) (by omega)]
  exact h0 w

/-- both old stamps of an unvisited non-`V0` vertex avoid the window (the probe-verified COVER
    statement: with Dense, every number of `[c0, ts)` is an old event of a `V0` or visited vertex) -/
def I2aFull (c0 : Nat) (V0 : W → Prop) (a b : W → Nat) (s : DS W) : Prop :=
  ∀ w, w ∉ s.vis → ¬ V0 w → ¬ (c0 ≤ a w ∧ a w < s.ts) ∧ ¬ (c0 ≤ b w ∧ b w < s.ts)

theorem I2aFull.pre {c0 : Nat} {V0 : W → Prop} {a b : W → Nat} {s : DS W} (h : I2aFull c0 V0 a b s) :
    I2a c0 V0 a s := fun w hw hv => (h w hw hv).1

/-- exit completeness (probe-verified, 5410/5410): when a non-`V0` vertex `u` exits, every non-`V0`
    vertex whose old pre lies in `[c0, b u]` has been visited -/
def ExitC (c0 : Nat) (V0 : W → Prop) (a b : W → Nat) (s : DS W) (u : W) : Prop :=
  ¬ V0 u → ∀ w, ¬ V0 w → c0 ≤ a w → a w ≤ b u → w ∈ s.vis

end LNF.Reducible.DfsDel
