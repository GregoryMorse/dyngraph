module
public import OrdinaryBFSDeletionFirstLayer
public import OrdinaryBFSDeletionWindowLevels

@[expose] public section

set_option autoImplicit false

/-! BFS:28. The first repair sweep stores the new depth on exactly the
vertices it writes. The retained prefix and every untouched old vertex
keep their stored level values. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionFirstLevels
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSDeletionEntry
open OrdinaryBFSDeletionFirstWindow OrdinaryBFSDeletionFirstInputs OrdinaryBFSDeletionFirstLayer
open OrdinaryBFSDeletionScan OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionDispatch
open OrdinaryBFSDeletionRepairWindow OrdinaryBFSDeletionWindowCoverage OrdinaryBFSDeletionWindowLevels
open ArxivBFSBridge
variable {α : Type} [DecidableEq α]

theorem first_stored_levels (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (edge : old.parent y = some x) :
    ∃ start out, firstRepair old r tree sizes x y pred = some (.running start out) ∧
      ∀ v, out.body.tree.level v =
        if v ∈ out.written then some start.depth else (guardState old).level v := by
  obtain ⟨start,entered,scanned,facts⟩ :=
    first_guard_facts E r x y old valid tree linked sizes counts pred rows edge
  obtain ⟨other,initialized,_,_,_,_,retained,_⟩ :=
    active_guard E r x y old valid tree linked sizes counts pred rows edge
  have equal := Entry.repair.inj (Option.some.inj (entered.symm.trans initialized))
  have stored : start.tree.level = (guardState old).level := by rw [equal,retained,linked.levels]
  obtain ⟨pending,offered,owners,before,_⟩ := first_parameters E r x y old valid pred start facts edge
  have targets (p v : α) (member : v ∈ start.scan.candidates p) : Below old.parent y v :=
    ((facts.listed p v).1 member).1
  let i := start.window.first
  let fuel := start.window.last+1-i
  let body := initialBody start
  obtain ⟨out,returned,_,_,_,_,_⟩ :=
    run_window r start.depth start.scan (Below old.parent y) facts.partition targets
      fuel i body facts.ready pending offered owners before
  have layer (v : α) : v ∈ out.written ↔ OrdinaryBFSFirstLayerMetric.AtDistance
      (Dynamic.update false E x y) r v start.depth :=
    (run_window_members r start.depth start.scan (Below old.parent y) facts.partition targets
      fuel i body facts.ready pending offered owners before out returned v).trans
        (first_hits_layer E r x y old valid tree linked sizes counts pred rows edge start facts scanned v)
  have safe (j : Nat) (p : α) (lower : i ≤ j) (upper : j < i+fuel)
      (read : body.numbering.read j = some p) :
      body.tree.level p = some (old.level x) ∧ p ∉ out.written := by
    have owner := (owner_window E r x y old valid pred start facts p).1 ⟨j,lower,upper,read⟩
    refine ⟨by simp [body,initialBody,stored,guardState,owner.1,owner.2],?_⟩
    intro emits
    have prev := (early_distances E r x y p old valid edge _ (Nat.le_refl _)).2 owner
    have earlier := ((layer p).1 emits).2 _ prev.1
    have newDepth := facts.depth
    omega
  have ready (v : α) (mem : v ∈ out.written) :
      body.tree.level v = some (old.level x+1) ∨ (Below old.parent y v ∧ body.excluded v = false) := by
    by_cases affected : Below old.parent y v
    · exact .inr ⟨affected,rfl⟩
    · have atDepth := (layer v).1 mem
      have inOld := old_member_from_walk E r x y v old valid _ atDepth.1
      have outside := outside_shortest E r x y v old valid inOld affected
      have oldEq := Nat.le_antisymm (outside.2 _ atDepth.1) (atDepth.2 _ outside.1)
      exact .inl (by simp [body,initialBody,stored,guardState,inOld,oldEq,facts.depth])
  refine ⟨start,out,?_,?_⟩
  · simp [firstRepair,entered,show runWindow r start.depth start.scan
      (start.window.last+1-start.window.first) start.window.first (initialBody start) = some out from returned]
  · intro v
    have update := run_window_levels r (old.level x) start.scan (Below old.parent y) facts.partition targets
      fuel i body facts.ready pending offered owners before out (by simpa [facts.depth] using returned) safe ready v
    simpa [body,initialBody,stored,facts.depth] using update

end DynamicLexBFS.OrdinaryBFSDeletionFirstLevels
