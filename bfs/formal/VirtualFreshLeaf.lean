import VirtualDiscovery

/-! A newly discovered target is a leaf after attachment. Consequently
Python's default depth traversal during static insertion has no child
work; dynamic reparenting uses the separately proved delayed-depth path. -/
namespace DynamicLexBFS.VirtualFreshLeaf
open VirtualTree VirtualDiscovery
variable {α : Type} [DecidableEq α]

theorem childless (r p w : α) (state : State α) (hm : Model r state) (hr : Real r state)
    (hp : state.present p = true) (hw : state.present w = false) :
    ∀ v, (hit r p w state).1.parent v ≠ some w := by
  have hc := correct_cost r p w state hm hr hp
  have hnot : ¬state.present w = true := by rw [hw]; decide
  have hwr : w ≠ r := fun he => hnot (he ▸ hm.root_present)
  have hf := hc.1.fields
  rw [ite_eq_right hnot] at hf
  intro v hraw
  have hnormal := (raw_nonroot r (hit r p w state).1 v w hwr).mpr hraw
  by_cases hv : v = w
  · subst v
    have hfield : parent r (hit r p w state).1 w = some p := by
      simpa only [fields,AuxFields.put,ite_true] using congrArg (fun f : AuxFields.State α => f.parent w) hf
    have he : p = w := Option.some.inj (hfield.symm.trans hnormal)
    subst p
    exact hnot hp
  · have hfield : parent r (hit r p w state).1 v = parent r state v := by
      simpa only [fields,AuxFields.put,ite_eq_right hv] using congrArg (fun f : AuxFields.State α => f.parent v) hf
    have hold := (parent_some_raw r state v w (hfield.symm.trans hnormal)).1
    exact hnot (hm.parent_present v w hold).2

theorem empty_children (r p w : α) (state : State α) (hm : Model r state) (hr : Real r state)
    (hp : state.present p = true) (hw : state.present w = false) :
    IndexedLinks.Rep (hit r p w state).1.children (OwnedChildLists.sentinel w) [] := by
  have hc := correct_cost r p w state hm hr hp
  have hleaf := childless r p w state hm hr hp hw
  obtain ⟨rows,hrows,howners⟩ := hc.1.valid.children
  have he : rows w = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    exact hleaf v ((howners w v).mp hv)
  simpa only [he,List.map_nil] using hrows w

end DynamicLexBFS.VirtualFreshLeaf
