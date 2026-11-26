module

public import LNF.Reducible.SourceLnfRehangClearPrefix

public section

/-! Logical lexical operands of the actual overlay closures, and literal
    readonly eff/find_loop_head with both eff evaluations preserved. Existing
    local-function token erasure is reused; physical closure layout is open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure SourceLnfClosureCapture where
  overlay : SourceLnfOverlayLayout
  pred : Nat
  tree : Nat

@[expose] def sourceLnfIntSubscript (heap : Heap) (address : Nat) (key : Int) : Option Int := do
  let value ← readSubscript heap (.reference address) (.integer key)
  match value with | .integer number => some number | _ => none

@[expose] def sourceLnfEff (heap : Heap) (layout : SourceLnfOverlayLayout) (node : Int) : Option Int := do
  let overlaid ← sourceGraphKeyContains heap layout.heads node
  sourceLnfIntSubscript heap (if overlaid then layout.heads else layout.headers) node

def sourceLnfFindGuard (heap : Heap) (layout : SourceLnfOverlayLayout) (node head : Int) : Option Bool := do
  let old ← sourceLnfIntSubscript heap layout.headers node
  let outer ← if old ≠ 0 then some true else sourceGraphKeyContains heap layout.heads node
  if !outer then return false
  let effective ← sourceLnfEff heap layout node
  let ancestor ← sourceCallerAncestor heap layout.intervals effective head
  return !ancestor

inductive SourceLnfFindRun (heap : Heap) (layout : SourceLnfOverlayLayout) (head : Int) : Int → Int → Prop where
  | done {node : Int} (guard : sourceLnfFindGuard heap layout node head = some false) :
      SourceLnfFindRun heap layout head node node
  | step {node next final : Int} (guard : sourceLnfFindGuard heap layout node head = some true)
      (assignment : sourceLnfEff heap layout node = some next)
      (tail : SourceLnfFindRun heap layout head next final) : SourceLnfFindRun heap layout head node final

theorem sourceLnfEff_overlay {heap : Heap} {layout : SourceLnfOverlayLayout} {node result : Int}
    (member : sourceGraphKeyContains heap layout.heads node = some true)
    (read : sourceLnfIntSubscript heap layout.heads node = some result) :
    sourceLnfEff heap layout node = some result := by simp [sourceLnfEff, member, read]

theorem sourceLnfEff_base {heap : Heap} {layout : SourceLnfOverlayLayout} {node result : Int}
    (member : sourceGraphKeyContains heap layout.heads node = some false)
    (read : sourceLnfIntSubscript heap layout.headers node = some result) :
    sourceLnfEff heap layout node = some result := by simp [sourceLnfEff, member, read]

theorem sourceLnfFindGuard_zero_unoverlaid {heap : Heap} {layout : SourceLnfOverlayLayout} {node head : Int}
    (read : sourceLnfIntSubscript heap layout.headers node = some 0)
    (member : sourceGraphKeyContains heap layout.heads node = some false) :
    sourceLnfFindGuard heap layout node head = some false := by simp [sourceLnfFindGuard, read, member]

end LNF.Reducible.DfsD3
