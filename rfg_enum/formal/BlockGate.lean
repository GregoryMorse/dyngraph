module
public import BlockCycles

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem support_inside_edge {E : V → V → Prop} {S : V → Prop} {a b : V}
    (edge : UndirectedSupport (inside E S) a b) : inside (UndirectedSupport E) S a b := by
  rcases edge.2 with forward | backward
  · exact ⟨forward.1, forward.2.1, edge.1, Or.inl forward.2.2⟩
  · exact ⟨backward.2.1, backward.1, edge.1, Or.inr backward.2.2⟩

theorem inside_support_reach_symmetric {E : V → V → Prop} {S : V → Prop} {a b : V}
    (path : Reach (inside (UndirectedSupport E) S) a b) :
    Reach (inside (UndirectedSupport E) S) b a :=
  reach_mono (fun _ _ edge => ⟨edge.2.1, edge.1, support_symmetric edge.2.2⟩)
    (reach_reverse path)

theorem walk_inside_vertices {E : V → V → Prop} {S : V → Prop} {a b : V}
    {xs : List V} (walk : Walk (inside E S) a xs b) (last : S b) :
    ∀ v, v ∈ xs ++ [b] → S v := by
  intro v hit
  rcases (show v ∈ xs ∨ v = b by simpa using hit) with member | same
  · exact walk_sources_inside walk v member
  · exact same ▸ last

theorem walk_target_vertices {E : V → V → Prop} {S : V → Prop} {a b : V}
    {xs : List V} (walk : Walk (fun u v => E u v ∧ S v) a xs b) (start : S a) :
    ∀ v, v ∈ xs ++ [b] → S v := by
  induction walk with
  | @nil a =>
      intro v hit
      have same : v = a := by simpa using hit
      exact same ▸ start
  | @cons a d b xs edge tail ih =>
      intro v hit
      rcases (show v = a ∨ v ∈ xs ++ [b] by simpa using hit) with same | later
      · exact same ▸ start
      · exact ih edge.2 v later

theorem path_snoc_fresh {E : V → V → Prop} {a b c : V} {xs : List V}
    (path : Path E a xs b) (edge : E b c) (fresh : c ∉ xs ++ [b]) :
    Path E a (xs ++ [b]) c := by
  have nd : ((xs ++ [b]) ++ [c]).Nodup := List.nodup_append.mpr
    ⟨path_vertices_nodup path, by simp, by
      intro v hit w last same
      have wc : w = c := by simpa using last
      have vc : v = c := same.trans wc
      exact fresh (vc ▸ hit)⟩
  exact walk_nodup_is_path (walk_append (path_to_walk path) (.cons edge .nil)) nd

/-- An outside connected component cannot attach to two distinct
vertices of a maximal support block. Otherwise its path would be
confined to the block while containing an outside vertex. -/
theorem support_block_boundary_unique {E : V → V → Prop} {B : V → Prop}
    {a b u v : V} (block : SupportBlock E B) (left : B a) (right : B b)
    (outsideU : ¬ B u) (outsideV : ¬ B v)
    (outsidePath : Reach (inside (UndirectedSupport E) (fun w => ¬ B w)) u v)
    (firstEdge : UndirectedSupport E u a) (secondEdge : UndirectedSupport E v b) : a = b := by
  apply Classical.byContradiction
  intro different
  obtain ⟨xs, path⟩ := reach_has_path outsidePath
  have allOutside := walk_inside_vertices (path_to_walk path) outsideV
  have simple := path_mono (fun _ _ edge => edge.2.2) path
  have freshB : b ∉ xs ++ [v] := fun hit => allOutside b hit right
  have lastPath := path_snoc_fresh simple secondEdge freshB
  have freshA : a ∉ (xs ++ [v]) ++ [b] := by
    intro hit
    rcases List.mem_append.mp hit with hit | last
    · exact allOutside a hit left
    · exact different (by simpa using last)
  have whole := Path.cons (support_symmetric firstEdge) lastPath freshA
  have member := support_block_path_confined block left right whole u
    (List.mem_cons.mpr (Or.inr (List.mem_append_left [b] (path_start_mem simple))))
  exact outsideU member

def BlockOutsideComponent (E : V → V → Prop) (B : V → Prop) (r v : V) : Prop :=
  ¬ B v ∧ Reach (inside (UndirectedSupport E) (fun w => ¬ B w)) r v

theorem block_outside_component_boundary_unique {E : V → V → Prop} {B : V → Prop}
    {r u v a b : V} (block : SupportBlock E B)
    (first : BlockOutsideComponent E B r u) (second : BlockOutsideComponent E B r v)
    (left : B a) (right : B b) (firstEdge : E u a) (secondEdge : E v b) : a = b := by
  have outsidePath := reach_trans (inside_support_reach_symmetric first.2) second.2
  exact support_block_boundary_unique block left right first.1 second.1 outsidePath
    ⟨fun same => first.1 (same ▸ left), Or.inl firstEdge⟩
    ⟨fun same => second.1 (same ▸ right), Or.inl secondEdge⟩

theorem path_first_block_entry {E : V → V → Prop} {B : V → Prop}
    {r b : V} {xs : List V} (outsideRoot : ¬ B r) (last : B b) (path : Path E r xs b) :
    ∃ u a ps qs, BlockOutsideComponent E B r u ∧ B a ∧ E u a ∧
      Path E a qs b ∧ xs = ps ++ u :: qs := by
  rcases walk_first_missing (F := fun u v => E u v ∧ ¬ B v) (path_to_walk path) with all | missing
  · have out := walk_target_vertices all outsideRoot b (by simp)
    exact False.elim (out last)
  · obtain ⟨ps, qs, u, a, split, preWalk, edge, missingEdge, postWalk⟩ := missing
    have entryMember : B a := Classical.byContradiction (fun notMember => missingEdge ⟨edge, notMember⟩)
    have out := walk_target_vertices preWalk outsideRoot
    have preOld := walk_mono (fun _ _ retained => retained.1) preWalk
    have preInside := walk_inside_of_vertices preOld out
    have outsideReach := reach_mono (fun _ _ support => support_inside_edge support)
      (directed_reach_support (walk_to_reach preInside))
    have wholeND : ((ps ++ [u]) ++ (qs ++ [b])).Nodup := by
      simpa [split, List.append_assoc] using path_vertices_nodup path
    have postPath := walk_nodup_is_path postWalk (List.nodup_append.mp wholeND).2.1
    exact ⟨u, a, ps, qs, ⟨out u (by simp), outsideReach⟩, entryMember, edge, postPath, split⟩

/-- The entry is derived from the root's outside component. Other
outside components may attach at other articulations; the theorem does
not mistakenly assert a single entry for all edges into the block. -/
theorem support_block_gate {E : V → V → Prop} {B : V → Prop} {r : V}
    (strong : Strong E) (block : SupportBlock E B) (outsideRoot : ¬ B r) :
    ∃ a, B a ∧ ∀ b xs, B b → Path E r xs b →
      ∃ ps qs, Path E a qs b ∧ xs = ps ++ qs ∧
        ∀ v, v ∈ qs ++ [b] → v ∈ xs ++ [b] := by
  obtain ⟨b, member⟩ := block.1
  obtain ⟨xs, path⟩ := reach_has_path (strong r b)
  obtain ⟨u, a, _, _, sender, entry, edge, _, _⟩ := path_first_block_entry outsideRoot member path
  refine ⟨a, entry, ?_⟩
  intro t ys target otherPath
  obtain ⟨v, d, ps, qs, otherSender, otherEntry, otherEdge, suffix, split⟩ :=
    path_first_block_entry outsideRoot target otherPath
  have same := block_outside_component_boundary_unique block sender otherSender entry otherEntry edge otherEdge
  subst d
  refine ⟨ps ++ [v], qs, suffix, ?_, ?_⟩
  · simpa [List.append_assoc] using split
  · intro w hit
    rw [split]
    have joined : w ∈ (ps ++ [v]) ++ (qs ++ [t]) := List.mem_append_right _ hit
    simpa [List.append_assoc] using joined

end ReducibleFlow.Formal

