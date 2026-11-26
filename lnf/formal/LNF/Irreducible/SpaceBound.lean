module

public import LNF.Irreducible.SpaceRecords

public section

/-! L07 (paper claim: `prop:space`, "the maintained state occupies Θ(n+m+R) space, and R = O(nm)
is tight").

Computational model: space counts stored words, one per stored item.  The maintained state is the
header map (one word per vertex), the type map (one word per vertex), the record entries (one word
per record incidence, `R = recSize`) and the edge relation (one word per edge, `m = edgeCount`).
`stateWords` is exactly this count, so `Θ(n+m+R)` is `stateWords_theta`; the tight cubic family is
`fam_state_words_ge`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- Words stored by the maintained state: headers, types, record entries, edges. -/
noncomputable def stateWords (K : CState) (C : NConf Nat) (verts O : List Nat) : Nat :=
  verts.length + verts.length + recSize K verts O + edgeCount C verts

/-- `Θ(n+m+R)`: between `n+m+R` and `2(n+m+R)` words. -/
theorem stateWords_theta (K : CState) (C : NConf Nat) (verts O : List Nat) :
    verts.length + edgeCount C verts + recSize K verts O ≤ stateWords K C verts O ∧
      stateWords K C verts O ≤ 2 * (verts.length + edgeCount C verts + recSize K verts O) := by
  unfold stateWords; constructor <;> omega

/-- `R ≤ n·m` gives the polynomial upper bound `2n + m + n·m`. -/
theorem stateWords_le {C : NConf Nat} {verts O : List Nat}
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) :
    stateWords (KK C verts O) C verts O ≤
      verts.length + verts.length + O.length * edgeCount C verts + edgeCount C verts := by
  have := recSize_le edgeIn parentIn memO sort
  unfold stateWords; omega

/-- On the family the state holds at least `R = d·k²` words, with `n = d + 2k + 1` vertices. -/
theorem fam_state_words_ge (d k : Nat) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    d * (k * k) ≤ stateWords (KK (famConf d k hd hk) (fverts d k) (fO d k))
      (famConf d k hd hk) (fverts d k) (fO d k) := by
  have := fam_recSize d k hd hk
  unfold stateWords; omega

end LNF.Irreducible
