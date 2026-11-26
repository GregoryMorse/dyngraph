module

public import LNF.Irreducible.DispatchHdr
import LNF.Irreducible.PrefixFacts

public section

/-! Rebuild exactness at one stage (shared by the insertion and deletion dispatches).

For a stage `h` of the construction on `G` with prefix state `st`, any worklist closure whose
lift `lf` agrees with the construction's representative (`LiftAgrees`) and that is seeded with
the stage's full seed set pops exactly the representatives of the stage's body. A rebuild after
a deletion is such a closure on the post-state graph, so it assigns exactly the vertices whose
post-state header is the stage. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}

/-- Full-seed rebuild exactness: the worklist closure is the set of body representatives. -/
theorem rebuild_exact (c : Ctx G O done h R') {lf : Nat → Nat}
    (L : LiftAgrees G (done.foldl (step G) CState.init) h lf) (r : Nat) :
    Lfp (seeds G (done.foldl (step G) CState.init) h) (levelEmit G (done.foldl (step G) CState.init) h lf) r ↔
      Fact G (done.foldl (step G) CState.init) h (.b r) := by
  obtain ⟨S0, _⟩ := prefix_stage c
  have entV : ∀ gg p, p ∈ (done.foldl (step G) CState.init).ent gg → p.1 ∈ G.verts :=
    fun gg p m => (S0.ent gg p.1 p.2 m).2.2.1
  exact ⟨fun l => level_sound L entV (fun s hs => Fact.seed hs) l, fun f => fact_lfp L entV f⟩

/-- The closure's non-stage members are exactly the vertices whose final header is the stage. -/
theorem rebuild_hdr (c : Ctx G O done h R') {lf : Nat → Nat}
    (L : LiftAgrees G (done.foldl (step G) CState.init) h lf) {r : Nat} (rh : r ≠ h)
    (l : Lfp (seeds G (done.foldl (step G) CState.init) h)
      (levelEmit G (done.foldl (step G) CState.init) h lf) r) :
    (collapse G O).hdr r = some h :=
  fact_hdr_final c ((rebuild_exact c L r).mp l) rh

end

end LNF.Irreducible
