module
public import OrdinaryBFSLayerPredecessors
public import OrdinaryBFSLayerRecords
public import OrdinaryBFSHeadQueueExit
public import OrdinaryBFSMixedChildren

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. The ordered scans visit vertices within the current
layer. On every new hit, the target still has its original fields.
The trace then gives an exact first-hit log for the later work. -/
namespace DynamicLexBFS.OrdinaryBFSNextScanLog
open OrdinaryBFSState OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSFirstLayerTree
open OrdinaryBFSFirstLayerMetric OrdinaryBFSHeadQueueExit OrdinaryBFSLayerOffer OrdinaryBFSLayerScan
open OrdinaryBFSLayerTrace OrdinaryBFSLayerRecords OrdinaryBFSScanLocality OrdinaryBFSNextScanMetric
open OrdinaryBFSLayerPredecessors
open OrdinaryBFSMixedChildren
variable {α : Type} [DecidableEq α]

structure Stable (r y : α) (old : State α) (all : List α) (s : OrdinaryBFSParentBody.State α) : Prop where
  original : ∀ v, s.queues.exclude v = false →
    VirtualTree.parent r s.tree v = old.parent v ∧ s.tree.level v = (oldFields old).level v
  marked : ∀ v, v = y ∨ v ∈ all → s.queues.exclude v = true

structure Exclusions (G : α → α → Bool) (r : α) (old : State α) (lvl : Nat)
    (s : OrdinaryBFSParentBody.State α) : Prop where
  known : ∀ v, s.queues.exclude v = true → ∃ d ≤ lvl+1, AtDistance G r v d
  registered : ∀ v d, d ≤ lvl → AtDistance G r v d → Improved old d v → s.queues.exclude v = true
  original : ∀ v, s.queues.exclude v = false → VirtualTree.parent r s.tree v = old.parent v ∧
    s.tree.level v = (oldFields old).level v

def MarkedChildren (old : State α) (y : α) (all written : List α) (s : Queues α) : Prop :=
  ∀ v p, v ≠ y → v ∉ all → old.parent v = some p → p ∈ all → p ∈ written → s.exclude v = true

structure Recorded (G : α → α → Bool) (succ : α → List α) (r y : α) (old : State α) (target : Nat)
    (all written emitted scanned : List α) (s t : Queues α) (log : List (Batch α)) : Prop where
  sequence : visited log = emitted
  exact : t = replay old.parent s log
  unique : (targets log).Nodup
  fresh : ∀ v ∈ targets log, s.exclude v = false
  neighbors : ∀ b ∈ log, b.hits.Sublist (succ b.scanner)
  source : ∀ b ∈ log, b.hits ≠ [] → b.scanner ∈ scanned
  sound : ∀ v ∈ targets log, AtDistance G r v (target+2)
  improved : ∀ v, v ≠ y → v ∉ all → Improved old (target+2) v →
    (∃ p ∈ scanned, v ∈ succ p) → v ∈ targets log ∨ s.exclude v = true
  firstImproved : ∀ b ∈ log, ∀ v ∈ b.hits, Improved old (target+2) v →
    ∀ p ∈ scanned, v ∈ succ p → emitted.idxOf b.scanner ≤ emitted.idxOf p
  equalTie : ∀ left b right, log = left ++ b::right →
    ∀ v ∈ b.hits, ∀ p, old.level v = target+2 → old.parent v = some p → p ≠ b.scanner →
      p ∉ written ++ (visited left ++ [b.scanner])
  captureTie : ∀ left b right, log = left ++ b::right →
    b.scanner ∈ scanned →
    ∀ v ∈ succ b.scanner, ∀ p, old.level v = target+2 → old.parent v = some p →
      (p = b.scanner ∨ p ∉ written ++ (visited left ++ [b.scanner])) →
      v ∈ targets (left ++ [b]) ∨ s.exclude v = true

theorem prepend_quiet_vertex (G : α → α → Bool) (succ : α → List α) (r y q : α)
    (old : State α) (target : Nat) (all done xs scans : List α) (s t : Queues α) (log : List (Batch α))
    (quiet : q ∉ scans)
    (tail : Recorded G succ r y old target all (done ++ [q]) xs scans s t log) :
    Recorded G succ r y old target all done (q::xs) scans s t (⟨q,[]⟩::log) := by
  let first : Batch α := ⟨q,[]⟩
  refine ⟨?_,tail.exact,tail.unique,tail.fresh,?_,?_,tail.sound,tail.improved,?_,?_,?_⟩
  · exact congrArg (List.cons q) tail.sequence
  · intro b member
    rcases List.mem_cons.mp member with eq | later
    · subst b
      exact List.nil_sublist _
    · exact tail.neighbors b later
  · intro b member hit
    exact tail.source b ((List.mem_cons.mp member).resolve_left (fun eq => hit (congrArg Batch.hits eq))) hit
  · intro b member v hit improved p scanned edge
    have later : b ∈ log := (List.mem_cons.mp member).resolve_left (fun eq => by rw [eq] at hit; cases hit)
    have bActive := tail.source b later (fun absent => by rw [absent] at hit; cases hit)
    have bAway : b.scanner ≠ q := fun eq => quiet (eq ▸ bActive)
    have pAway : p ≠ q := fun eq => quiet (eq ▸ scanned)
    have earliest := tail.firstImproved b later v hit improved p scanned edge
    simpa [List.idxOf_cons,bAway,pAway,Ne.symm bAway,Ne.symm pAway] using Nat.succ_le_succ earliest
  · intro left b right split v hit p depth owns other
    cases left with
    | nil =>
      have eq : first = b := (List.cons.inj (show first::log = b::right from split)).1
      subst b
      cases hit
    | cons a earlier =>
      obtain ⟨eq,remaining⟩ := List.cons.inj (show first::log = a::(earlier ++ b::right) from split)
      subst a
      simpa [visited,first,List.append_assoc] using tail.equalTie earlier b right remaining v hit p depth owns other
  · intro left b right split scanned v edge p depth owns cutoff
    cases left with
    | nil =>
      have eq : first = b := (List.cons.inj (show first::log = b::right from split)).1
      subst b
      exact False.elim (quiet scanned)
    | cons a earlier =>
      obtain ⟨eq,remaining⟩ := List.cons.inj (show first::log = a::(earlier ++ b::right) from split)
      subst a
      exact tail.captureTie earlier b right remaining scanned v edge p depth owns
        (by simpa [visited,first,List.append_assoc] using cutoff)

theorem prepend_quiet (G : α → α → Bool) (succ : α → List α) (r y : α)
    (old : State α) (target : Nat) (all done row xs scans : List α) (s t : Queues α) (log : List (Batch α))
    (quiet : ∀ q ∈ row, q ∉ scans)
    (tail : Recorded G succ r y old target all (done ++ row) xs scans s t log) :
    ∃ batches, Recorded G succ r y old target all done (row ++ xs) scans s t batches := by
  induction row generalizing done with
  | nil => exact ⟨log,by simpa using tail⟩
  | cons q row ih =>
    have later : Recorded G succ r y old target all ((done ++ [q]) ++ row) xs scans s t log := by
      simpa [List.append_assoc] using tail
    obtain ⟨batches,recorded⟩ := ih (done ++ [q]) (fun v mem => quiet v (List.mem_cons_of_mem _ mem)) later
    exact ⟨_,prepend_quiet_vertex G succ r y q old target all done _ scans s t batches (quiet q (by simp)) recorded⟩

theorem studied_mixed_log (E : α → α → Bool) (succ : α → List α) (r x y : α)
    (old : State α) (h : Valid E r old) (target write : Nat)
    (all : List α)
    (distances : ∀ q ∈ all, AtDistance (Dynamic.update true E x y) r q (target+1))
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (done xs scans : List α) (s t : OrdinaryBFSParentBody.State α)
    (trace : Writes succ r (target+1) (fromState old write) done xs scans s t)
    (unique : xs.Nodup) (covered : scans ⊆ all) (active : ∀ q ∈ xs, q ∈ all → q ∈ scans)
    (stable : Stable r y old all s)
    (registered : ∀ v d, d ≤ target+1 → AtDistance (Dynamic.update true E x y) r v d →
      Improved old d v → s.queues.exclude v = true)
    (workInside : ∀ owner, bucket s.queues.here owner ⊆ all)
    (closed : MarkedChildren old y all done s.queues) :
    ∃ log, Recorded (Dynamic.update true E x y) succ r y old target all done xs scans s.queues t.queues log ∧
      Stable r y old all t := by
  let G := Dynamic.update true E x y
  induction trace with
  | empty =>
    refine ⟨[],⟨rfl,rfl,by simp [targets],by simp [targets],by simp,by simp,by simp [targets],?_,by simp,?_,?_⟩,stable⟩
    · intro v _ _ _ witness
      obtain ⟨p,mem,_⟩ := witness
      simp at mem
    · intro _ _ _ impossible
      simp at impossible
    · intro _ _ _ impossible
      simp at impossible
  | @quiet done row rest scans s m t tree queues positions trace ih =>
    have separated := List.nodup_append.mp unique
    have quiet (q : α) (mem : q ∈ row) : q ∉ scans := fun hit =>
      separated.2.2 q mem q ((scans_sublist succ r (target+1) (fromState old write) _ _ _ _ _ trace).subset hit) rfl
    have supported (q : α) (mem : q ∈ rest) (live : q ∈ all) : q ∈ scans :=
      active q (List.mem_append_right _ mem) live
    have closed' : MarkedChildren old y all (done ++ row) m.queues := by
      intro v p away outside parent live written
      rw [queues]
      rcases List.mem_append.mp written with before | added
      · exact closed v p away outside parent live before
      · exact False.elim (quiet p added (active p (List.mem_append_left _ added) live))
    have stable' : Stable r y old all m := by
      constructor
      · intro v fresh
        rw [tree]
        exact stable.original v (queues ▸ fresh)
      · intro v marked
        rw [queues]
        exact stable.marked v marked
    obtain ⟨log,recorded,finalStable⟩ := ih separated.2.1 covered supported stable'
      (by simpa only [queues] using registered) (by simpa only [queues] using workInside) closed'
    rw [queues] at recorded
    obtain ⟨batches,combined⟩ := prepend_quiet G succ r y old target all done row rest scans s.queues t.queues
      log quiet recorded
    exact ⟨batches,combined,finalStable⟩
  | @scan owner done q xs scans s m t scanned rest ih =>
    have qIn : q ∈ all := covered (by simp)
    have qDistance := distances q qIn
    have qRoot : q ≠ r := by
      intro eq
      have atRoot : AtDistance G r r (target+1) := eq ▸ qDistance
      have zero := atRoot.2 0 .root
      omega
    obtain ⟨out,run,queues⟩ := scanned.scan
    let select := eligible m.tree.level m.tree.parent q (target+1) (done ++ [q]) (bucket s.queues.here owner)
    have frame (v : α) (fresh : s.queues.exclude v = false) :
        VirtualTree.parent r m.tree v = old.parent v ∧ m.tree.level v = (oldFields old).level v := by
      have other : v ≠ q := by
        intro eq
        subst v
        have marked := stable.marked q (Or.inr qIn)
        simp [fresh] at marked
      have saved := stable.original v fresh
      exact ⟨(scanned.parent v other).trans saved.1,(scanned.level v other).trans saved.2⟩
    have locality := scan_local (place s.numbering q) m.tree.level m.tree.parent owner q (target+1)
      (succ q) s.queues out run
    have stillMarked (v : α) (mark : s.queues.exclude v = true) : m.queues.exclude v = true :=
      queues.symm ▸ locality.excluded v mark
    have oldTag (v : α) (fresh : m.queues.exclude v = false) : s.queues.exclude v = false := by
      apply Bool.eq_false_iff.mpr
      intro tagged
      have still := stillMarked v tagged
      simp [fresh] at still
    have keep : Stable r y old all m :=
      ⟨fun v fresh => frame v (oldTag v fresh),fun v hit => stillMarked v (stable.marked v hit)⟩
    have registered' : ∀ v d, d ≤ target+1 → AtDistance G r v d → Improved old d v →
        m.queues.exclude v = true :=
      fun v d within distance improved => stillMarked v (registered v d within distance improved)
    have apart (v : α) (unmarked : s.queues.exclude v = false) : v ≠ y ∧ v ∉ all := by
      constructor
      · intro same
        have tag := stable.marked v (Or.inl same)
        simp [unmarked] at tag
      · intro occurs
        have tag := stable.marked v (Or.inr occurs)
        simp [unmarked] at tag
    have parentInfo (v : α) (fresh : s.queues.exclude v = false) :
        m.tree.parent v = some q ↔ old.parent v = some q := by
      rw [←VirtualTree.raw_nonroot r m.tree v q qRoot,(frame v fresh).1]
    have oldDeep (v : α) (owns : old.parent v = some q) : target+2 ≤ old.level v := by
      obtain ⟨_,qOld,level⟩ := old_child_depth E r old h q v owns
      have minimum := old_lower E r old h x y q (target+1) qDistance qOld
      omega
    have nextOnly (v : α) (_ : v ∈ succ q) (unmarked : s.queues.exclude v = false)
        (allowed : select v = true) : m.tree.level v ≠ some (target+1) := by
      intro equal
      have owns := eligible_same_level m.tree.level m.tree.parent q v (target+1) (done ++ [q])
        (bucket s.queues.here owner) equal allowed
      have oldOwns := (parentInfo v unmarked).mp owns
      have vOld := (old_child_depth E r old h q v oldOwns).1
      have before := (frame v unmarked).2
      have sameLevel : old.level v = target+1 := by
        simpa [oldFields,guardState,vOld,equal] using before.symm
      have lower := oldDeep v oldOwns
      omega
    have prefix' := place_prefix (fromState old write) s.numbering done scanned.ready.written q scanned.fresh
    have positive := positive_prefix E r old h write (done ++ [q]) (place s.numbering q) prefix'
    obtain ⟨hits,picked,captured⟩ :=
      scan_record (fromState old write) s.numbering done (succ q) s.queues m.tree.level m.tree.parent owner q
        (target+1) out scanned.ready.written scanned.fresh positive nextOnly run
    have precise : NewHits s.queues select (succ q) hits := picked
    have adjust : m.queues = OrdinaryBFSLayerScan.record q old.parent s.queues hits := by
      refine queues.trans (captured.trans (record_congr m.tree.parent old.parent s.queues q hits ?_))
      intro v mem
      exact parentInfo v ((precise.exact v).mp mem).2.1
    have marksChildren (v : α) (outside : v ∉ all) (original : old.parent v = some q) :
        m.queues.exclude v = true := by
      rw [adjust,record_exclude]
      by_cases tagged : s.queues.exclude v = true
      · exact Or.inl tagged
      · have vOld := (old_child_depth E r old h q v original).1
        have fresh := Bool.eq_false_iff.mpr tagged
        have vNotQ : v ≠ q := fun eq => outside (eq.symm ▸ qIn)
        have vLevel : m.tree.level v = some (old.level v) := by
          simpa [oldFields,guardState,vOld] using (frame v fresh).2
        have raw := (parentInfo v fresh).mpr original
        have found : ParentState.first E r old.order v = some q := h.earliest ▸ original
        have edge := (ArxivBFSBridge.first_edges E r v q old.order found).2
        have visit := (successors q v).mpr (ArxivBFSMonotonic.insert_includes E x y q v edge)
        exact Or.inr ((precise.exact v).mpr ⟨visit,fresh,
          by simp [select,eligible,vNotQ,vLevel,raw]⟩)
    have closed' : MarkedChildren old y all (done ++ [q]) m.queues := by
      intro v p away outside parent pAll pWritten
      rcases List.mem_append.mp pWritten with prior | recent
      · rw [queues]
        exact locality.excluded v (closed v p away outside parent pAll prior)
      · have same := List.mem_singleton.mp recent
        subst p
        exact marksChildren v outside parent
    have sameHere : m.queues.here = s.queues.here :=
      (congrArg Queues.here adjust).trans (record_here s.queues q old.parent hits)
    have workStill : ∀ p, bucket m.queues.here p ⊆ all := by rw [sameHere]; exact workInside
    have tiesNow (v p : α) (mem : v ∈ hits) (oldDepth : old.level v = target+2)
        (previous : old.parent v = some p) (different : p ≠ q) : p ∉ done ++ [q] := by
      obtain ⟨_,unmarked,selected⟩ := (precise.exact v).mp mem
      obtain ⟨away,outside⟩ := apart v unmarked
      obtain ⟨vOld,_,depth⟩ := old_child_depth E r old h p v previous
      have pRoot : p ≠ r := by intro eq; rw [eq,h.view.root_level] at depth; omega
      have vOther : v ≠ q := fun eq => outside (eq.symm ▸ qIn)
      have logical := (frame v unmarked).1.trans previous
      have raw := (VirtualTree.raw_nonroot r m.tree v p pRoot).mp logical
      have vLevel : m.tree.level v = some ((target+1)+1) := by
        simpa [oldFields,guardState,vOld,oldDepth] using (frame v unmarked).2
      have choice : p ∉ done ++ [q] ∨ p ∈ bucket s.queues.here owner := by
        simpa [select,eligible,vOther,vLevel,raw,different] using selected
      intro written
      have member := workInside owner (choice.resolve_left (fun notWritten => notWritten written))
      have earlier := (List.mem_append.mp written).resolve_right (by simp [different])
      have marked := closed v p away outside previous member earlier
      simp [unmarked] at marked
    have takesTie (v p : α) (neighbor : v ∈ succ q) (fresh : s.queues.exclude v = false)
        (oldDepth : old.level v = target+2) (previous : old.parent v = some p)
        (cut : p = q ∨ p ∉ done ++ [q]) : v ∈ hits := by
      have outside := (apart v fresh).2
      obtain ⟨vOld,_,depth⟩ := old_child_depth E r old h p v previous
      have pRoot : p ≠ r := by intro eq; rw [eq,h.view.root_level] at depth; omega
      have other : v ≠ q := fun eq => outside (eq.symm ▸ qIn)
      have raw := (VirtualTree.raw_nonroot r m.tree v p pRoot).mp ((frame v fresh).1.trans previous)
      have vLevel : m.tree.level v = some ((target+1)+1) := by
        simpa [oldFields,guardState,vOld,oldDepth] using (frame v fresh).2
      refine (precise.exact v).mpr ⟨neighbor,fresh,?_⟩
      rcases cut with same | waiting
      · subst p
        simp [select,eligible,other,vLevel,raw]
      · have different : p ≠ q := fun eq => waiting (by simp [eq])
        have notBefore : p ∉ done := fun mem => waiting (List.mem_append_left _ mem)
        simp [select,eligible,other,vLevel,raw,different,notBefore]
    have supported : scans ⊆ all := fun _ mem => covered (List.mem_cons_of_mem _ mem)
    have tailUnique := List.nodup_cons.mp unique
    have active' (v : α) (mem : v ∈ xs) (selected : v ∈ all) : v ∈ scans := by
      exact (List.mem_cons.mp (active v (List.mem_cons_of_mem _ mem) selected)).resolve_left
        (fun eq => tailUnique.1 (eq ▸ mem))
    obtain ⟨tail,recorded,finalStable⟩ := ih tailUnique.2 supported active' keep registered' workStill closed'
    let first : Batch α := ⟨q,hits⟩
    have exactTargets : targets (first::tail) = hits ++ targets tail := rfl
    have soundHit (v : α) (mem : v ∈ hits) : AtDistance G r v (target+2) := by
      obtain ⟨neighbor,unmarked,selected⟩ := (precise.exact v).mp mem
      have outside := (apart v unmarked).2
      have lower (vOld : v ∈ old.order) : target+2 ≤ old.level v := by
        have vLevel : m.tree.level v = some (old.level v) := by
          simpa [oldFields,guardState,vOld] using (frame v unmarked).2
        by_cases owns : m.tree.parent v = some q
        · exact oldDeep v ((parentInfo v unmarked).mp owns)
        · apply Nat.le_of_not_gt
          intro tooLow
          have notHigher : ¬(target+1)+1 < old.level v := by omega
          have notEqual : old.level v ≠ (target+1)+1 := by omega
          have other : v ≠ q := fun eq => outside (eq.symm ▸ qIn)
          simp [select,eligible,other,vLevel,owns,notHigher,notEqual] at selected
      exact next_distance_of_unmarked E r old x y q v (target+1) s.queues.exclude registered qDistance
        ((successors q v).mp neighbor) unmarked lower
    have takesImproved (v : α) (fresh : s.queues.exclude v = false)
        (new : Improved old (target+2) v) (adjacent : v ∈ succ q) : v ∈ hits := by
      have outside := (apart v fresh).2
      have other : v ≠ q := fun eq => outside (eq.symm ▸ qIn)
      have vLevel := (frame v fresh).2
      have yes : select v = true := by
        by_cases seen : v ∈ old.order
        · have bound := new seen
          have known : m.tree.level v = some (old.level v) := by simpa [oldFields,guardState,seen] using vLevel
          simp [select,eligible,other,known,show (target+1)+1 < old.level v by omega]
        · have missing : m.tree.level v = none := by simpa [oldFields,guardState,seen] using vLevel
          simp [select,eligible,other,missing]
      exact (precise.exact v).mpr ⟨adjacent,fresh,yes⟩
    refine ⟨first::tail,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,finalStable⟩
    · change q::visited tail = q::xs
      rw [recorded.sequence]
    · change t.queues = replay old.parent (OrdinaryBFSLayerScan.record q old.parent s.queues hits) tail
      rw [←adjust]
      exact recorded.exact
    · rw [exactTargets]
      refine List.nodup_append.mpr ⟨precise.nodup,recorded.unique,?_⟩
      intro a observed b subsequent eq
      subst b
      have already : m.queues.exclude a = true := by
        rw [adjust,record_exclude]
        exact Or.inr observed
      have new := recorded.fresh a subsequent
      simp [new] at already
    · intro v member
      rw [exactTargets] at member
      rcases List.mem_append.mp member with hit | later
      · exact ((precise.exact v).mp hit).2.1
      · have new := recorded.fresh v later
        cases tag : s.queues.exclude v
        · rfl
        · have earlier := locality.excluded v tag
          rw [←queues,new] at earlier
          cases earlier
    · intro b seen
      rcases List.mem_cons.mp seen with eq | otherwise
      · subst b
        exact precise.inOrder
      · exact recorded.neighbors b otherwise
    · intro b seen nonempty
      rcases List.mem_cons.mp seen with head | later
      · subst b
        simp [first]
      · exact List.mem_cons_of_mem _ (recorded.source b later nonempty)
    · intro v member
      rw [exactTargets] at member
      rcases List.mem_append.mp member with hit | later
      · exact soundHit v hit
      · exact recorded.sound v later
    · intro v away outside new witness
      rw [exactTargets]
      by_cases already : s.queues.exclude v = true
      · exact Or.inr already
      · have fresh := Bool.eq_false_iff.mpr already
        left
        obtain ⟨p,seen,adjacent⟩ := witness
        rcases List.mem_cons.mp seen with current | later
        · subst p
          exact List.mem_append_left _ (takesImproved v fresh new adjacent)
        · rcases recorded.improved v away outside new ⟨p,later,adjacent⟩ with scheduled | marked
          · exact List.mem_append_right _ scheduled
          · rw [adjust,record_exclude] at marked
            exact List.mem_append_left _ (marked.resolve_left already)
    · intro b seen v chosen new p pMem adjacent
      rcases List.mem_cons.mp seen with head | after
      · subst b
        change (q::xs).idxOf q ≤ (q::xs).idxOf p
        simp
      · by_cases own : b.scanner = q
        · simp [own]
        · have different : p ≠ q := by
            intro eq
            subst p
            have stillFresh := recorded.fresh v (List.mem_flatMap.mpr ⟨b,after,chosen⟩)
            have here := takesImproved v (oldTag v stillFresh) new adjacent
            have marked : m.queues.exclude v = true := by rw [adjust,record_exclude]; exact Or.inr here
            simp [stillFresh] at marked
          have pInTail := (List.mem_cons.mp pMem).resolve_left different
          have earliest := recorded.firstImproved b after v chosen new p pInTail adjacent
          simpa [List.idxOf_cons,own,different,Ne.symm own,Ne.symm different] using Nat.succ_le_succ earliest
    · intro left b right split v member p vDepth prior different
      cases left with
      | nil =>
        have headEq : first = b := (List.cons.inj (show first::tail = b::right from split)).1
        subst b
        exact tiesNow v p member vDepth prior different
      | cons first' earlier =>
        obtain ⟨headEq,tailEq⟩ := List.cons.inj (show first::tail = first'::(earlier ++ b::right) from split)
        subst first'
        have step := recorded.equalTie earlier b right tailEq v member p vDepth prior different
        simpa [visited,first,List.append_assoc] using step
    · intro left b right split isScanned v neighbor p vDepth prior cutoff
      cases left with
      | nil =>
        have headEq : first = b := (List.cons.inj (show first::tail = b::right from split)).1
        subst b
        by_cases tagged : s.queues.exclude v = true
        · exact Or.inr tagged
        · exact Or.inl (List.mem_flatMap.mpr ⟨first,by simp,
            takesTie v p neighbor (Bool.eq_false_iff.mpr tagged) vDepth prior cutoff⟩)
      | cons first' earlier =>
        obtain ⟨headEq,tailEq⟩ := List.cons.inj (show first::tail = first'::(earlier ++ b::right) from split)
        subst first'
        have before : p = b.scanner ∨ p ∉ (done ++ [q]) ++ (visited earlier ++ [b.scanner]) := by
          simpa [visited,first,List.append_assoc] using cutoff
        have located : b.scanner ∈ xs := by
          rw [←recorded.sequence]
          exact List.mem_map.mpr ⟨b,List.mem_iff_append.mpr ⟨earlier,right,tailEq⟩,rfl⟩
        have later : b.scanner ∈ scans :=
          (List.mem_cons.mp isScanned).resolve_left (fun eq => tailUnique.1 (eq ▸ located))
        rcases recorded.captureTie earlier b right tailEq later v neighbor p vDepth prior before with seen | tagged
        · exact Or.inl (List.mem_append_right hits seen)
        · rw [adjust,record_exclude] at tagged
          exact tagged.elim Or.inr (fun seen => Or.inl (List.mem_append_left _ seen))

theorem studied_scan_log (E : α → α → Bool) (succ : α → List α) (r x y owner : α)
    (old : State α) (h : Valid E r old) (target write : Nat) (all : List α)
    (distances : ∀ q ∈ all, AtDistance (Dynamic.update true E x y) r q (target+1))
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (done xs : List α) (s t : OrdinaryBFSParentBody.State α)
    (trace : Trace succ r owner (target+1) (fromState old write) done xs s t)
    (unique : xs.Nodup) (covered : xs ⊆ all) (stable : Stable r y old all s)
    (registered : ∀ v d, d ≤ target+1 → AtDistance (Dynamic.update true E x y) r v d →
      Improved old d v → s.queues.exclude v = true)
    (workInside : ∀ p, bucket s.queues.here p ⊆ all)
    (closed : MarkedChildren old y all done s.queues) :
    ∃ log, Recorded (Dynamic.update true E x y) succ r y old target all done xs xs s.queues t.queues log ∧
      Stable r y old all t :=
  studied_mixed_log E succ r x y old h target write all distances successors done xs xs s t
    (writes_of_scans succ r owner (target+1) (fromState old write) done xs s t trace) unique covered
    (fun _ member _ => member) stable registered workInside closed

end DynamicLexBFS.OrdinaryBFSNextScanLog
