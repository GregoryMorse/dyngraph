module
public import FringeGrouping
public import Completion

@[expose] public section


/-! Derive the unpopped leaf-input contract from a valid stored recording.
The leaf map here is its canonical abstraction; building it scans the tree
and is not included in the fringe cost. Its efficient maintenance remains
a separate representation-refinement obligation.
-/
namespace DynamicLexBFS.FringeInput
open History Size Completion Fringe FringeGrouping
variable {α : Type}

def leafRows : Tree α → Nat → List (α × Nat)
  | .cell C, i => C.map (fun v => (v,i))
  | .done v _, i => [(v,i)]
  | .branch _ _ _ l r, i => leafRows l (i+1) ++ leafRows r (i+1+nodes l)

theorem leafRows_vertices (h : Tree α) (i : Nat) :
    (leafRows h i).map Prod.fst = vertices h := by
  induction h generalizing i with
  | cell C => simp [leafRows,vertices,List.map_map,Function.comp_def]
  | done _ _ => rfl
  | branch _ _ _ _ _ ihl ihr => simp only [leafRows,List.map_append,ihl,ihr,vertices]

theorem live_sublist (T : Nat) (h : Tree α) (i : Nat) :
    (liveLeaves T h i).Sublist (leafRows h i) := by
  induction h generalizing i with
  | cell C => exact .refl _
  | done v s => simp only [liveLeaves,leafRows]; split <;> simp
  | branch _ _ _ _ _ ihl ihr => exact (ihl _).append (ihr _)

theorem cutLabels_vertices (T : Nat) (h : Tree α) (i : Nat) :
    (cutLabels T h i).map Prod.fst = (fringe (cut T h)).flatten := by
  induction h generalizing i with
  | cell C => by_cases he : C = [] <;> simp [cutLabels,cut,fringe,he,List.map_map,Function.comp_def]
  | done v s => simp only [cutLabels,cut]; split <;> simp [fringe]
  | branch k s cache l r ihl ihr =>
    simp only [cutLabels,cut]; split
    · by_cases he : vertices l ++ vertices r = [] <;> simp [fringe,he,List.map_map,Function.comp_def]
    · simp only [List.map_append,fringe,List.flatten_append,ihl,ihr]

theorem live_vertices (T : Nat) (h : Tree α) (hc : Chronological 0 h) :
    (liveLeaves T h 1).map Prod.fst = (fringe (cut T h)).flatten := by
  have hh := congrArg (List.map Prod.fst) (certificate_cut_targets T h hc)
  simpa [List.map_map,Function.comp_def,cutLabels_vertices] using hh

theorem equivalent_fringe_vertices (h h' : Tree α) (he : Equiv h h') :
    (fringe h).flatten.Perm (fringe h').flatten := by
  induction he with
  | @cell C D hp =>
    have hnil := perm_nil_iff hp
    by_cases hc : C = []
    · have hd := hnil.mp hc; simp [fringe,hc,hd]
    · have hd : D ≠ [] := fun h => hc (hnil.mpr h)
      simpa [fringe,hc,hd] using hp
  | done _ _ => exact .refl _
  | branch _ _ ihl ihr => simpa only [fringe,List.flatten_append] using ihl.append ihr

theorem ready_fringe_vertices [DecidableEq α] (E : α → α → Bool) (r : α) (V seen : List α)
    (h : Tree α) (hr : Ready E r V seen h) :
    (fringe h).flatten.Perm (remaining V seen) := by
  obtain ⟨reference,he,hf⟩ := hr.partition
  have hh := equivalent_fringe_vertices h reference he
  rw [hf] at hh
  exact hh.trans (Partition.classes_vertices E seen (remaining V seen))

variable [DecidableEq α]

theorem remaining_suffix (V pre suffix : List α) (hn : V.Nodup)
    (ho : (pre ++ suffix).Nodup) (hs : pre ++ suffix ⊆ V) :
    (suffix ++ remaining V (pre ++ suffix)).Perm (remaining V pre) := by
  have hsuf := (List.nodup_append.mp ho).2.1
  have hdis : ∀ v ∈ suffix, v ∉ pre := by
    intro v hv hp
    exact (List.nodup_append.mp ho).2.2 v hp v hv rfl
  have hleft : (suffix ++ remaining V (pre ++ suffix)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hsuf,hn.filter _,?_⟩
    intro v hv w hw he
    have hm := (mem_remaining V (pre ++ suffix) w).mp hw
    exact hm.2 (by simp [← he,hv])
  apply MemberLists.perm_of_membership hleft (hn.filter _)
  intro v
  change v ∈ suffix ++ remaining V (pre ++ suffix) ↔ v ∈ remaining V pre
  simp only [List.mem_append,mem_remaining]
  constructor
  · intro hh
    rcases hh with hv | ⟨hv,hnot⟩
    · exact ⟨hs (by simp [hv]),hdis v hv⟩
    · exact ⟨hv,fun hp => hnot (Or.inl hp)⟩
  · intro hh
    by_cases hv : v ∈ suffix
    · exact Or.inl hv
    · exact Or.inr ⟨hh.1,by simp [hh.2,hv]⟩

theorem lookup_unique_member (xs : List (α × Nat)) (z : α × Nat)
    (hn : (xs.map Prod.fst).Nodup) (hz : z ∈ xs) : xs.lookup z.1 = some z.2 := by
  induction xs with
  | nil => simp at hz
  | cons a xs ih =>
    rcases a with ⟨a,b⟩
    have hh := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hz with he | hm
    · subst z; simp
    · have hne : z.1 ≠ a := by
        intro he
        exact hh.1 (List.mem_map.mpr ⟨z,hm,he⟩)
      simp only [List.lookup_cons,show (z.1 == a) = false by simp [hne]]
      exact ih hh.2 hm

def attach (h : Tree α) (input : List α) : List (α × Nat) :=
  input.map (fun v => (v,((leafRows h 1).lookup v).getD 0))

theorem attach_live (T : Nat) (h : Tree α) (hn : (vertices h).Nodup) :
    attach h ((liveLeaves T h 1).map Prod.fst) = liveLeaves T h 1 := by
  simp only [attach,List.map_map,Function.comp_def]
  calc
    _ = (liveLeaves T h 1).map id := by
      apply List.map_congr_left
      intro z hz
      have hh := lookup_unique_member (leafRows h 1) z (by simpa [leafRows_vertices] using hn)
        ((live_sublist T h 1).subset hz)
      simp [hh]
    _ = _ := List.map_id _

theorem attach_input (T : Nat) (h : Tree α) (input : List α)
    (hn : (vertices h).Nodup) (hi : input.Perm ((liveLeaves T h 1).map Prod.fst)) :
    (attach h input).Perm (liveLeaves T h 1) := by
  have hp := hi.map (fun v => (v,((leafRows h 1).lookup v).getD 0))
  change (attach h input).Perm (attach h ((liveLeaves T h 1).map Prod.fst)) at hp
  simpa only [attach_live T h hn] using hp

/-- The suffix-plus-residue input coverage is DERIVED from the old valid
order and its stored history. It is no longer a caller-supplied permutation
of liveLeaves. The canonical leaf lookup itself is built from stored h. -/
theorem stored_input_contract (E : α → α → Bool) (r : α) (V pre suffix : List α)
    (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup) (hne : pre ≠ [])
    (ho : RootedOrder E r V (pre ++ suffix))
    (he : Equiv stored (run E 1 (pre ++ suffix) (initial r V))) :
    (attach stored (suffix ++ remaining V (pre ++ suffix))).Perm (liveLeaves pre.length stored 1) := by
  have hpv := ((valid_append E r [] pre suffix 1 _).mp ho.2.2.2).1
  have ready := ready_prefix E r V pre hr hn hne hpv
  have hfullne : pre ++ suffix ≠ [] := by simp [List.append_eq_nil_iff,hne]
  have full := ready_prefix E r V (pre ++ suffix) hr hn hfullne ho.2.2.2
  have hb := run_bounded E pre 1 pre.length (initial r V)
    (History.bounded_mono 0 pre.length (Nat.zero_le _) _ (initial_bounded r V)) (by omega)
  have hcut := cut_equiv pre.length he
  rw [run_append,show 1+pre.length=pre.length+1 by omega] at hcut
  have hprefix := hcut.trans (recover_prefix pre.length E suffix _ hb)
  have hready := ready_equiv E r V pre (cut pre.length stored) _ ready hprefix
  have hperm := ready_fringe_vertices E r V pre _ hready
  have hc := (chronological_equiv _ _ he 0).mpr (recorded_chronological E r V (pre ++ suffix))
  rw [← live_vertices pre.length stored hc] at hperm
  have hinput := (remaining_suffix V pre suffix hn ho.2.1 full.subset).trans hperm.symm
  apply attach_input pre.length stored _ _ hinput
  exact he.vertices.symm.nodup (run_sound E 1 (pre ++ suffix) _ (initial_sound r V hr hn)).2

theorem stored_input_targets (E : α → α → Bool) (r : α) (V pre suffix : List α)
    (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup) (hne : pre ≠ [])
    (ho : RootedOrder E r V (pre ++ suffix))
    (he : Equiv stored (run E 1 (pre ++ suffix) (initial r V))) :
    (labels pre.length stored (attach stored (suffix ++ remaining V (pre ++ suffix)))).Perm
      (cutLabels pre.length stored 1) := by
  apply labels_cut_permutation
  · exact (chronological_equiv _ _ he 0).mpr (recorded_chronological E r V (pre ++ suffix))
  · exact stored_input_contract E r V pre suffix stored hr hn hne ho he

end DynamicLexBFS.FringeInput
