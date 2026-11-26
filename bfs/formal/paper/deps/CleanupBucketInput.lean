module
public import CleanupResidue

@[expose] public section

/-! Construct the cleanup stream from maintained old positions and the
computed new live partition. Membership, bounds and unique bucket keys
follow from the two stored search models, not a supplied deletion list. -/
namespace DynamicLexBFS.CleanupBucketInput
open Completion CleanupBuckets CleanupBucketIndex CleanupBucketOrder CleanupResidue
variable {α : Type} [DecidableEq α]

def order (old : GlobalOrder.State α) (current : OrderCore.State α) (T : Nat) : List α × Nat :=
  let residue := read current
  let buckets := build (key old.position T) residue.1 (old.count-T)
  (buckets.1,residue.2+buckets.2+2)

theorem order_correct_cost (Eold Enew : α → α → Bool) (r : α) (V pre post suffix : List α)
    (old current : OrderCore.State α) (hold : OrderCore.Model Eold r V (pre ++ post) old)
    (hnew : OrderCore.Model Enew r V (pre ++ suffix) current) (hr : r ∈ V) (hn : V.Nodup) :
    (order old.globalOrder current pre.length).1 = post.reverse.filter (fun v => !current.machine.visited v) ∧
      (order old.globalOrder current pre.length).2 ≤ 18*(remaining V pre).length+12 := by
  have hread := read_correct_cost Enew r V (pre ++ suffix) current hnew hr hn
  have hne : pre ++ post ≠ [] := by
    intro h
    have hh := hold.rooted.1
    rw [h] at hh
    cases hh
  have hready := ready_prefix Eold r V (pre ++ post) hr hn hne hold.rooted.2.2.2
  have hx : ∀ v ∈ (read current).1, v ∉ pre := by
    intro v hv hpre
    have hm := (mem_remaining V (pre ++ suffix) v).mp (hread.1.mem_iff.mp hv)
    exact hm.2 (List.mem_append_left _ hpre)
  have hc : ∀ v ∈ post, v ∈ (read current).1 ↔ (!current.machine.visited v) = true := by
    intro v hv
    have hV := hready.subset (List.mem_append_right pre hv)
    rw [read_members Enew r V (pre ++ suffix) current hnew hr hn v]
    cases hh : current.machine.visited v with
    | false =>
      have hs : v ∉ pre ++ suffix := by
        intro hm
        have ht := (hread.2.2 v).mpr hm
        rw [hh] at ht
        cases ht
      simp only [hV,hs,not_false_eq_true,and_self,Bool.not_false]
    | true =>
      have hs := (hread.2.2 v).mp hh
      simp only [hV,hs,not_true_eq_false,and_false,Bool.not_true,Bool.false_eq_true]
  have hb := build_order_cost old.globalOrder.position pre post (read current).1
    (fun v => !current.machine.visited v) hold.globalOrder.2.1 hold.rooted.2.1 hx hc
  have hcount : old.globalOrder.count-pre.length = post.length := by
    rw [hold.globalOrder.2.2,List.length_append]
    omega
  have hpost : post.length ≤ (remaining V pre).length := by
    apply (List.nodup_append.mp hold.rooted.2.1).2.1.length_le_of_subset
    intro v hv
    apply (mem_remaining V pre v).mpr
    refine ⟨hready.subset (List.mem_append_right pre hv),?_⟩
    intro hpre
    exact (List.nodup_append.mp hold.rooted.2.1).2.2 v hpre v hv rfl
  have hresidue : (remaining V (pre ++ suffix)).length ≤ (remaining V pre).length := by
    have hnodup : (remaining V (pre ++ suffix)).Nodup := hn.filter _
    apply hnodup.length_le_of_subset
    intro v hv
    have hm := (mem_remaining V (pre ++ suffix) v).mp hv
    exact (mem_remaining V pre v).mpr ⟨hm.1,fun hh => hm.2 (List.mem_append_left _ hh)⟩
  have hlen := hread.1.length_eq
  have hreadCost := hread.2.1
  have hbucketCost := hb.2
  simp only [order,hcount]
  exact ⟨hb.1,by omega⟩

end DynamicLexBFS.CleanupBucketInput
