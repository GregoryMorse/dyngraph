module
public import StoredUpdate

@[expose] public section

/-! Instantiate the old-event charge on the actual maintained certificate,
then eliminate event count from the same stored update's selected charge.
This is a primitive count, not an expectation theorem for dictionaries. -/
namespace DynamicLexBFS.StoredUpdateBound
open History Completion CertificateHeap IndexedCost
variable {α : Type} [DecidableEq α]

theorem old_event_bound (E : α → α → Bool) (r : α) (V pre suffix : List α) (stored : Tree α)
    (hr : r ∈ V) (hn : V.Nodup) (hne : pre ≠ [])
    (ho : RootedOrder E r V (pre ++ suffix))
    (he : Equiv stored (run E 1 (pre ++ suffix) (Size.initial r V))) :
    EventCharge.laterEvents pre.length stored ≤
      (remaining V pre).length+Size.weight (Size.degree E V) (remaining V pre) := by
  have hfull := ready_prefix E r V (pre ++ suffix) hr hn (by simp [hne]) ho.2.2.2
  have hnd := List.nodup_append.mp ho.2.1
  have hsubset : suffix ⊆ remaining V pre := by
    intro v hv
    apply (mem_remaining V pre v).mpr
    refine ⟨hfull.subset (List.mem_append_right pre hv),?_⟩
    intro hp
    exact hnd.2.2 v hp v hv rfl
  have hb : Bounded pre.length (run E 1 pre (Size.initial r V)) := run_bounded E pre 1 pre.length _
    (bounded_mono 0 pre.length (Nat.zero_le _) _ (Size.initial_bounded r V)) (by omega)
  have hvertices : (vertices (run E 1 pre (Size.initial r V))).Perm V :=
    (run_vertices E 1 pre _).trans (Size.initial_vertices r V hr)
  rw [StoredFinish.events_equiv pre.length he,run_append]
  exact EventCharge.suffix_event_charge pre.length (1+pre.length) E suffix V (remaining V pre)
    (run E 1 pre (Size.initial r V)) hb (hvertices.symm.nodup hn) hvertices hnd.2.1 hsubset

theorem core_affected_charge (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre suffix input : List α) (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α) (position : α → Option Nat)
    (succ pred : α → List α)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot])
    (ha : E pivot y = !ins) (ho : RootedOrder E r V (pre ++ pivot :: suffix))
    (hh : Equiv (interpret cells shape) (run E 1 (pre ++ pivot :: suffix) (Size.initial r V)))
    (hi : input = suffix ++ (fringe (interpret cells shape)).flatten)
    (hp : PrefixVisited.Positions position (pre ++ pivot :: suffix))
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w = true)
    (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E pivot y p v = true)
    (hclosed : Closed (Dynamic.update ins E pivot y) V) :
    let U := remaining V (pre ++ [pivot])
    (StoredUpdate.update state done shape (pre.length+1) hm.certificate hm.footprint input
      ins pivot y r position succ pred V.length).charge ≤
      50*mass (fun v => (succ v).length) U+2*mass (fun v => (pred v).length) U+
      16*Size.weight (Size.degree E V) U+151*U.length+102 := by
  have h := StoredUpdate.update_correct_cost ins E r pivot y V pre suffix input state done cells order shape
    position succ pred hm hd hr hn hy hkeep ha ho hh hi hp hsucc hsn hpred hclosed
  have he := old_event_bound E r V (pre ++ [pivot]) suffix (interpret cells shape) hr hn (by simp)
    (by simpa only [List.append_assoc,List.singleton_append] using ho)
    (by simpa only [List.append_assoc,List.singleton_append] using hh)
  simp only [List.length_append,List.length_singleton] at he
  have hcharge := h.2.2.2.2
  dsimp only
  omega

end DynamicLexBFS.StoredUpdateBound
