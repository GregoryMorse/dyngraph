module
public import OrdinaryBFSLayerTrace

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. For a head dispatch, an existing child is monitored and
an offered child is promoted. Both branches set the child's next-layer
depth. Scanning either child preserves every current parent's bucket. -/
namespace DynamicLexBFS.OrdinaryBFSHeadEffects
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSParentBody OrdinaryBFSParentLoop
open OrdinaryBFSLiveParent OrdinaryBFSLiveChildChain OrdinaryBFSCountedChildren OrdinaryBFSScanLocality
open OrdinaryBFSLayerTrace
variable {α : Type} [DecidableEq α]

def Kind (s : State α) (owner v : α) : Prop :=
  if v ∈ bucket s.queues.here owner then
    s.tree.parent v ≠ some owner ∧ s.queues.monitor v = false
  else s.tree.parent v = some owner ∧ s.queues.monitor v = true

structure Effects (r owner : α) (lvl : Nat) (done xs : List α) (s t : State α) : Prop where
  written : ∀ v ∈ xs, VirtualTree.parent r t.tree v = some owner ∧ t.tree.level v = some lvl
  parent : ∀ v, v ∉ xs → VirtualTree.parent r t.tree v = VirtualTree.parent r s.tree v
  level : ∀ v, v ∉ xs → t.tree.level v = s.tree.level v
  here : ∀ p ∈ done, t.queues.here p = s.queues.here p
  monitor : ∀ v, v ∉ xs → ∀ p ∈ done, p ≠ r →
    VirtualTree.parent r s.tree v = some p → t.queues.monitor v = s.queues.monitor v

theorem written_child (succ : α → List α) (r owner v : α) (lvl : Nat) (s : State α) (out : Result α)
    (run : emitChild succ r owner v lvl s = some out) (kind : Kind s owner v)
    (model : VirtualTree.Model r s.tree) (ownerRoot : owner ≠ r) (vRoot : v ≠ r) (different : owner ≠ v)
    (known : s.tree.present owner = true) (ownerLevel : (s.tree.level owner).getD 0+1 = lvl) :
    VirtualTree.parent r out.state.tree v = some owner ∧ out.state.tree.level v = some lvl := by
  rw [emitted_tree succ r owner v lvl s out run]
  by_cases picked : v ∈ bucket s.queues.here owner
  · have pending := kind
    rw [Kind,ite_eq_left picked] at pending
    rw [decide_eq_true picked,pending.2]
    obtain ⟨raw,level⟩ := OrdinaryBFSChildEdit.edit_promoted r s.tree owner v lvl model vRoot different known
      ownerLevel (Or.inl pending.1)
    exact ⟨(VirtualTree.raw_nonroot r _ v owner ownerRoot).mpr raw,level⟩
  · have ordinary := kind
    rw [Kind,ite_eq_right picked] at ordinary
    rw [decide_eq_false picked,ordinary.2,OrdinaryBFSChildEdit.edit]
    change VirtualTree.parent r s.tree v = some owner ∧ _ = some lvl
    exact ⟨(VirtualTree.raw_nonroot r _ v owner ownerRoot).mpr ordinary.1,by simp [VirtualLevels.setLevel]⟩

theorem walk_effects (succ : α → List α) (r owner : α) (lvl : Nat) (base : Numbering α)
    (done xs : List α) (s : State α) (out : Result α) (h : Ready r base done s) (active : owner ∈ done)
    (distinct : (done ++ xs).Nodup) (ownerRoot : owner ≠ r)
    (ownerLevel : (s.tree.level owner).getD 0+1 = lvl)
    (kinds : ∀ v ∈ xs, Kind s owner v)
    (run : runChildren succ r owner lvl s xs = some out) :
    Effects r owner lvl done xs s out.state ∧ out.adjacencyVisits = (xs.map (fun v => (succ v).length)).sum ∧
      Trace succ r owner lvl base done xs s out.state := by
  induction xs generalizing done s out with
  | nil =>
    simp only [runChildren,Option.some.injEq] at run
    subst out
    exact ⟨⟨by simp,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩,rfl,.empty rfl⟩
  | cons v vs ih =>
    have apart : ((done ++ [v]) ++ vs).Nodup := by simpa using distinct
    have fresh : v ∉ done := fun seen =>
      (List.nodup_append.mp (List.nodup_append.mp apart).1).2.2 v seen v (by simp) rfl
    have vRoot : v ≠ r := fun same => fresh (same.symm ▸ h.rootWritten)
    have different : owner ≠ v := fun same => fresh (same ▸ active)
    have known := h.donePresent owner active
    have mode := kinds v (by simp)
    have eligible : s.tree.present v = true ∨ v ∈ bucket s.queues.here owner := by
      by_cases hit : v ∈ bucket s.queues.here owner
      · exact Or.inr hit
      · rw [Kind,ite_eq_right hit] at mode
        exact Or.inl (h.monitored v mode.2)
    obtain ⟨first,executed,emitted⟩ := emit_child succ r base done s owner v lvl h active fresh eligible
    have localized := emitted_queue_local succ r owner v lvl s first executed
    have parents (w : α) (away : w ≠ v) := emitted_parent_frame succ r owner v w lvl s first executed
      h.tree vRoot different known away
    have step := written_child succ r owner v lvl s first executed mode h.tree ownerRoot vRoot different known ownerLevel
    have nextKinds (w : α) (mem : w ∈ vs) : Kind first.state owner w := by
      have wOther : w ≠ v := fun eq => (List.nodup_cons.mp (List.nodup_append.mp distinct).2.1).1 (eq ▸ mem)
      have wMode := kinds w (List.mem_cons_of_mem v mem)
      have raw : (first.state.tree.parent w = some owner) ↔ (s.tree.parent w = some owner) := by
        rw [←VirtualTree.raw_nonroot r first.state.tree w owner ownerRoot,parents w wOther,
          ←VirtualTree.raw_nonroot r s.tree w owner ownerRoot]
      have bucketFrame := localized.here owner different
      have sameBucket : bucket first.state.queues.here owner = bucket s.queues.here owner := by
        simp only [bucket,bucketFrame]
      have marked : s.queues.exclude w = true := by
        by_cases queued : w ∈ bucket s.queues.here owner
        · exact h.marked.queued owner w (Or.inl queued)
        · rw [Kind,ite_eq_right queued] at wMode
          exact h.marked.monitored w wMode.2
      have monitor := localized.monitor w (Or.inl marked)
      unfold Kind at wMode ⊢
      rw [sameBucket,monitor]
      by_cases queued : w ∈ bucket s.queues.here owner
      · rw [ite_eq_left queued] at wMode ⊢
        exact ⟨fun conflict => wMode.1 (raw.mp conflict),wMode.2⟩
      · rw [ite_eq_right queued] at wMode ⊢
        exact ⟨raw.mpr wMode.1,wMode.2⟩
    cases tailRan : runChildren succ r owner lvl first.state vs with
    | none => simp [runChildren,executed,tailRan] at run
    | some tail =>
      have shape : combine first tail = out := by simpa [runChildren,executed,tailRan,combine] using run
      subst out
      have active' : owner ∈ done ++ [v] := List.mem_append_left _ active
      have newLevel : (first.state.tree.level owner).getD 0+1 = lvl := by
        rw [emitted.levelFrame owner different]
        exact ownerLevel
      obtain ⟨later,paid,trace⟩ := ih (done ++ [v]) first.state tail emitted.ready active' apart newLevel nextKinds tailRan
      have scanned : v ∈ bucket s.queues.here owner ∨ s.queues.monitor v = true := by
        by_cases hit : v ∈ bucket s.queues.here owner
        · exact Or.inl hit
        · have watched := mode
          rw [Kind,ite_eq_right hit] at watched
          exact Or.inr watched.2
      have firstScan : ScannedChild succ r owner v lvl base done s first.state :=
        ⟨h,fresh,step.2,emission_scan succ r owner v lvl s first scanned executed,parents,emitted.levelFrame,
          OrdinaryBFSCountedChildren.emitted_tree succ r owner v lvl s first executed⟩
      refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,.step firstScan trace⟩
      · intro w mem
        rcases List.mem_cons.mp mem with eq | rest
        · subst w
          have untouched : v ∉ vs := (List.nodup_cons.mp (List.nodup_append.mp distinct).2.1).1
          exact ⟨(later.parent v untouched).trans step.1,(later.level v untouched).trans step.2⟩
        · exact later.written w rest
      · intro w outside
        have ne : w ≠ v := fun eq => outside (List.mem_cons.mpr (Or.inl eq))
        exact (later.parent w (fun mem => outside (List.mem_cons_of_mem _ mem))).trans (parents w ne)
      · intro w outside
        have ne : w ≠ v := fun eq => outside (List.mem_cons.mpr (Or.inl eq))
        exact (later.level w (fun mem => outside (List.mem_cons_of_mem _ mem))).trans (emitted.levelFrame w ne)
      · intro p mem
        have ne : p ≠ v := fun eq => fresh (eq ▸ mem)
        exact (later.here p (List.mem_append_left _ mem)).trans (localized.here p ne)
      · intro w outside p mem notRoot owns
        have wOther : w ≠ v := fun eq => outside (List.mem_cons.mpr (Or.inl eq))
        have pOther : p ≠ v := fun eq => fresh (eq ▸ mem)
        have ownsNow := (parents w wOther).trans owns
        have noWatch : first.state.tree.parent w ≠ some v := by
          have raw := (VirtualTree.raw_nonroot r first.state.tree w p notRoot).mp ownsNow
          exact fun eq => pOther (Option.some.inj (raw.symm.trans eq))
        exact (later.monitor w (fun mem => outside (List.mem_cons_of_mem _ mem)) p
          (List.mem_append_left _ mem) notRoot ownsNow).trans (localized.monitor w (Or.inr noWatch))
      · have visits := emitted.counts.2.2
        rw [ite_eq_left scanned] at visits
        simp [combine,visits,paid]

theorem head_live (succ : α → List α) (r owner : α) (lvl : Nat) (base : Numbering α) (done row : List α)
    (s : State α) (out : CursorResult α) (count : Nat)
    (h : Ready r base done s) (active : owner ∈ done) (real : ChildRow r s.tree owner row)
    (stored : count = row.length) (distinct : (done ++ (row ++ bucket s.queues.here owner)).Nodup)
    (ownerRoot : owner ≠ r) (ownerLevel : (s.tree.level owner).getD 0+1 = lvl)
    (kinds : ∀ v ∈ row ++ bucket s.queues.here owner, Kind s owner v)
    (sleep : s.queues.here owner = none → row = [])
    (run : runLiveParent succ r owner lvl s count = some out) :
    Effects r owner lvl done (row ++ bucket s.queues.here owner) s out.body.state ∧
      out.body.adjacencyVisits = ((row ++ bucket s.queues.here owner).map (fun v => (succ v).length)).sum ∧
      Trace succ r owner lvl base done (row ++ bucket s.queues.here owner) s out.body.state := by
  obtain ⟨actual,plain,computed⟩ := live_refines succ r base done s owner lvl row count h active real stored distinct
  have same := Option.some.inj (run.symm.trans computed)
  subst out
  by_cases quick : fast s owner row
  · have empty : row = [] := sleep quick.1
    have noPending : bucket s.queues.here owner = [] := by simp [bucket,quick.1]
    have shape : (⟨{s with numbering := advance s.numbering row.length},0,0,0⟩ : Result α) = actual := by
      simpa [runParent,quick] using plain
    subst actual
    rw [empty,noPending]
    exact ⟨⟨by simp,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩,rfl,.empty rfl⟩
  · rw [runParent,ite_eq_right quick] at plain
    exact walk_effects succ r owner lvl base done (row ++ bucket s.queues.here owner) s actual h active
      distinct ownerRoot ownerLevel kinds plain

end DynamicLexBFS.OrdinaryBFSHeadEffects
