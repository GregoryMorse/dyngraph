module
public import CleanupPositionFrame

@[expose] public section

/-! The actual computed deletion stream clears precisely the stale old
position entries. New suffix writes can precede bucket reads and clearing,
while producing the same final index as the earlier clear-first program. -/
namespace DynamicLexBFS.CleanupPositionJoin
open Completion CleanupResidue CleanupPositionFrame
variable {α : Type} [DecidableEq α]

theorem emitted_members (Eold Enew : α → α → Bool) (r : α) (V pre post suffix : List α)
    (old current : OrderCore.State α) (hold : OrderCore.Model Eold r V (pre ++ post) old)
    (hnew : OrderCore.Model Enew r V (pre ++ suffix) current) (hr : r ∈ V) (hn : V.Nodup)
    (v : α) :
    v ∈ (CleanupBucketInput.order old.globalOrder current pre.length).1 ↔ v ∈ post ∧ v ∉ suffix := by
  have ho := CleanupBucketInput.order_correct_cost Eold Enew r V pre post suffix old current hold hnew hr hn
  have hseen := (read_correct_cost Enew r V (pre ++ suffix) current hnew hr hn).2.2
  rw [ho.1,List.mem_filter,List.mem_reverse]
  constructor
  · rintro ⟨hp,hdead⟩
    refine ⟨hp,?_⟩
    intro hs
    have hv := (hseen v).mpr (List.mem_append_right pre hs)
    rw [hv] at hdead
    cases hdead
  · rintro ⟨hp,hs⟩
    have hpre : v ∉ pre := by
      intro hmem
      exact (List.nodup_append.mp hold.rooted.2.1).2.2 v hmem v hp rfl
    have hnot : v ∉ pre ++ suffix := by simpa only [List.mem_append,not_or] using And.intro hpre hs
    have hf : current.machine.visited v = false := by
      cases hv : current.machine.visited v with
      | false => rfl
      | true => exact False.elim (hnot ((hseen v).mp hv))
    exact ⟨hp,by simp only [hf,Bool.not_false]⟩

def finish (old : PositionStore.Store α) (T : Nat) (suffix dead : List α) : PositionStore.Store α × Nat :=
  let written := PositionStore.writeFrom old (T+1) suffix
  let cleared := PositionStore.clear written.1 dead
  (cleared.1,written.2+cleared.2+2)

theorem finish_correct_cost (Eold Enew : α → α → Bool) (r : α) (V pre post suffix : List α)
    (old current : OrderCore.State α) (hold : OrderCore.Model Eold r V (pre ++ post) old)
    (hnew : OrderCore.Model Enew r V (pre ++ suffix) current) (hr : r ∈ V) (hn : V.Nodup) :
    let dead := (CleanupBucketInput.order old.globalOrder current pre.length).1
    (finish old.globalOrder.position pre.length suffix dead).1 =
      (PositionStore.replace old.globalOrder.position pre.length post suffix).1 ∧
    (finish old.globalOrder.position pre.length suffix dead).2 ≤
      (PositionStore.replace old.globalOrder.position pre.length post suffix).2 := by
  let dead := (CleanupBucketInput.order old.globalOrder current pre.length).1
  have ho := CleanupBucketInput.order_correct_cost Eold Enew r V pre post suffix old current hold hnew hr hn
  have hdead : ∀ v, v ∈ dead ↔ v ∈ post ∧ v ∉ suffix :=
    emitted_members Eold Enew r V pre post suffix old current hold hnew hr hn
  have hlength : dead.length ≤ post.length := by
    change (CleanupBucketInput.order old.globalOrder current pre.length).1.length ≤ _
    rw [ho.1]
    have hf := List.length_filter_le (fun v => !current.machine.visited v) post.reverse
    simpa only [List.length_reverse] using hf
  refine ⟨clear_after_write old.globalOrder.position pre.length post suffix dead
    (List.nodup_append.mp hnew.rooted.2.1).2.1 hdead,?_⟩
  simp only [finish,PositionStore.replace,PositionStore.write_charge,PositionStore.clear_charge]
  change 2*suffix.length+2*dead.length+2 ≤ 2*post.length+2*suffix.length+2
  omega

theorem final_positions (Eold Enew : α → α → Bool) (r : α) (V pre post suffix : List α)
    (old current : OrderCore.State α) (hold : OrderCore.Model Eold r V (pre ++ post) old)
    (hnew : OrderCore.Model Enew r V (pre ++ suffix) current) (hr : r ∈ V) (hn : V.Nodup) :
    PrefixVisited.Positions
      (finish old.globalOrder.position pre.length suffix
        (CleanupBucketInput.order old.globalOrder current pre.length).1).1 (pre ++ suffix) := by
  rw [(finish_correct_cost Eold Enew r V pre post suffix old current hold hnew hr hn).1]
  exact (PositionStore.replace_correct_cost old.globalOrder.position pre.length pre post suffix rfl
    hold.globalOrder.2.1 hold.rooted.2.1 hnew.rooted.2.1).1

def staged (old : GlobalOrder.State α) (current : OrderCore.State α) (T : Nat)
    (suffix : List α) : PositionStore.Store α × Nat :=
  let written := PositionStore.writeFrom old.position (T+1) suffix
  let residue := read current
  let buckets := CleanupBuckets.build (CleanupBucketIndex.key written.1 T) residue.1 (old.count-T)
  let cleared := PositionStore.clear written.1 buckets.1
  (cleared.1,written.2+residue.2+buckets.2+cleared.2+4)

theorem staged_correct_cost (Eold Enew : α → α → Bool) (r : α) (V pre post suffix : List α)
    (old current : OrderCore.State α) (hold : OrderCore.Model Eold r V (pre ++ post) old)
    (hnew : OrderCore.Model Enew r V (pre ++ suffix) current) (hr : r ∈ V) (hn : V.Nodup) :
    (staged old.globalOrder current pre.length suffix).1 =
      (PositionStore.replace old.globalOrder.position pre.length post suffix).1 ∧
    (staged old.globalOrder current pre.length suffix).2 ≤
      (PositionStore.replace old.globalOrder.position pre.length post suffix).2+
        18*(remaining V pre).length+12 := by
  have hf := finish_correct_cost Eold Enew r V pre post suffix old current hold hnew hr hn
  have ho := CleanupBucketInput.order_correct_cost Eold Enew r V pre post suffix old current hold hnew hr hn
  have he := shared_bucket_reads Enew r V pre suffix current hnew hr hn old.globalOrder.position
    (pre.length+1) pre.length (old.globalOrder.count-pre.length)
  simp only [staged,he]
  refine ⟨hf.1,?_⟩
  have hfinish := hf.2
  have horder := ho.2
  simp only [finish,CleanupBucketInput.order] at hfinish horder
  omega

end DynamicLexBFS.CleanupPositionJoin
