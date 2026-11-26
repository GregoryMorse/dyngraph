module

import LNF.Irreducible.PreRank
import LNF.Irreducible.Phase3Run
import LNF.Irreducible.Phase1Collect
public import LNF.Irreducible.Phase2Retype

public section

/-! Stage exactness of Phase 3 on a restructured jungle (`irred:thm:r4`): the tree-edge deletion
(candidate set `CandSet`) and the adopting tree-edge insertion (`CandSetIns`).  The pre-state
collapse is taken over the pre-state order `Oc`, the post-state construction over the post-state
order `O`; coverage and the broken-link closure come from the Phase-1 collector theorems. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable {C C' : NConf Nat} {verts O Oc done R' : List Nat} {h x y : Nat}
  {top : Option Nat}

/-- **R4 stage exactness, tree-edge deletion.**  With the Phase-1 candidate set `CandSet` and a
complete Phase-2 run over a list `l` containing every candidate, the Phase-3 closure at stage `h`
(lifting by the normalized partial climb over the maintained map) is exactly the construction's
claimed set, and its non-stage members receive final header `h`. -/
theorem r4_stage_tree_del (D : P3Set C C' verts O Oc)
    (R : DelCtx C C' (KK C verts Oc) Oc x y top)
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F)
    {l : List Nat} {M : Nat → Option Nat}
    (run : DetachRun (KK C verts Oc) C'.jungle
      (CandSet (KK C verts Oc) C'.jungle top (fun k => C.jungle.Anc y k)) l M)
    (hl : ∀ v, CandSet (KK C verts Oc) C'.jungle top (fun k => C.jungle.Anc y k) v → v ∈ l)
    (r : Nat) :
    (Lfp (seeds (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h)
      (levelEmit (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h
        (flhP (Flow.ofConfiguration C' verts).anc
          (mixMap C C' verts Oc done
            (CandSet (KK C verts Oc) C'.jungle top (fun k => C.jungle.Anc y k)) M)
          (corrOf done (CandSet (KK C verts Oc) C'.jungle top (fun k => C.jungle.Anc y k)))
          (bodyOf' C' verts done
            (CandSet (KK C verts Oc) C'.jungle top (fun k => C.jungle.Anc y k))) h F n)) r ↔
      Fact (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h (.b r)) ∧
    (r ≠ h → Lfp (seeds (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h)
      (levelEmit (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h
        (flhP (Flow.ofConfiguration C' verts).anc
          (mixMap C C' verts Oc done
            (CandSet (KK C verts Oc) C'.jungle top (fun k => C.jungle.Anc y k)) M)
          (corrOf done (CandSet (KK C verts Oc) C'.jungle top (fun k => C.jungle.Anc y k)))
          (bodyOf' C' verts done
            (CandSet (KK C verts Oc) C'.jungle top (fun k => C.jungle.Anc y k))) h F n)) r →
      (collapse (Flow.ofConfiguration C' verts) O).hdr r = some h) :=
  r4_stage_del D (candset_hBk R)
    (All := CandSet (KK C verts Oc) C'.jungle top (fun k => C.jungle.Anc y k)) c F n hn hF
    (fun p pO np => not_bdiffers (candset_covers C C' verts D.edgeIn' D.parentIn' D.memOc D.sortc R p
      ((D.mem_eq p).mpr pO) np))
    (candset_hB R) run hl r

end

section
variable {C C' : NConf Nat} {verts O Oc done R' : List Nat} {h x y : Nat}

/-- **R4 stage exactness, adopting tree-edge insertion.** -/
theorem r4_stage_ins_adopt (D : P3Set C C' verts O Oc)
    (R : R1Ctx C C' (KK C verts Oc) Oc x y)
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F)
    {l : List Nat} {M : Nat → Option Nat}
    (run : DetachRun (KK C verts Oc) C'.jungle (CandSetIns (KK C verts Oc) C'.jungle y) l M)
    (hl : ∀ v, CandSetIns (KK C verts Oc) C'.jungle y v → v ∈ l) (r : Nat) :
    (Lfp (seeds (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h)
      (levelEmit (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h
        (flhP (Flow.ofConfiguration C' verts).anc
          (mixMap C C' verts Oc done (CandSetIns (KK C verts Oc) C'.jungle y) M)
          (corrOf done (CandSetIns (KK C verts Oc) C'.jungle y))
          (bodyOf' C' verts done (CandSetIns (KK C verts Oc) C'.jungle y)) h F n)) r ↔
      Fact (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h (.b r)) ∧
    (r ≠ h → Lfp (seeds (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h)
      (levelEmit (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h
        (flhP (Flow.ofConfiguration C' verts).anc
          (mixMap C C' verts Oc done (CandSetIns (KK C verts Oc) C'.jungle y) M)
          (corrOf done (CandSetIns (KK C verts Oc) C'.jungle y))
          (bodyOf' C' verts done (CandSetIns (KK C verts Oc) C'.jungle y)) h F n)) r →
      (collapse (Flow.ofConfiguration C' verts) O).hdr r = some h) :=
  r4_stage_del D (candset_ins_hBk R.upd (fun v p e => (R.hdrAnc v p e).1))
    (All := CandSetIns (KK C verts Oc) C'.jungle y) c F n hn hF
    (fun p pO np => not_bdiffers (candset_ins_covers verts D.edgeIn' D.parentIn' D.memOc D.sortc R p
      ((D.mem_eq p).mpr pO) np))
    (candset_ins_hB R.upd (fun v p e => (R.hdrAnc v p e).1)) run hl r

end

end LNF.Irreducible
