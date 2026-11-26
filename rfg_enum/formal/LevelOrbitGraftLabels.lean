module
public import LevelConeGraftReturnRecovery
public import LabelIso

@[expose] public section

/-! All original graph labels, not just quotient representatives, have
inverse coordinates in the entry/cone-content/free graft carrier. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev LevelOrbitGraftVertex (E : V → V → Prop) (h : V) (seeds : V → Prop) :=
  LevelConeGraftVertex (LevelOrbitConeRoot E h seeds) (LevelOrbitFreeLabel E h seeds)
    (fun x => LevelConeContentVertex E h x.val)

def levelOrbitGraftDecode {E : V → V → Prop} {h : V} {seeds : V → Prop} :
    LevelOrbitGraftVertex E h seeds → V
  | none => h
  | some (.inl pair) => pair.snd.val
  | some (.inr f) => f.val

noncomputable def levelOrbitGraftEncode (E : V → V → Prop) (h : V) (seeds : V → Prop)
    (v : V) : LevelOrbitGraftVertex E h seeds := by
  classical
  exact if root : v = h then none else
    if covered : LevelOrbitConeCovered E h seeds v then
      some (.inl ⟨⟨Classical.choose covered, (Classical.choose_spec covered).1⟩,
        ⟨v, (Classical.choose_spec covered).2⟩⟩)
    else some (.inr ⟨v, root, covered⟩)

theorem level_orbit_graft_content_pair_ext {E : V → V → Prop} {h : V} {seeds : V → Prop}
    {first second : Sigma (fun x : LevelOrbitConeRoot E h seeds => LevelConeContentVertex E h x.val)}
    (root : first.fst = second.fst) (vertex : first.snd.val = second.snd.val) : first = second := by
  obtain ⟨x, a⟩ := first
  obtain ⟨y, b⟩ := second
  change x = y at root
  cases root
  have same : a = b := Subtype.ext vertex
  cases same
  rfl

theorem level_orbit_graft_decode_encode (E : V → V → Prop) (h : V) (seeds : V → Prop)
    (v : V) : levelOrbitGraftDecode (levelOrbitGraftEncode E h seeds v) = v := by
  classical
  unfold levelOrbitGraftEncode
  split
  · rename_i root
    exact root.symm
  · split <;> rfl

theorem level_orbit_graft_encode_root (E : V → V → Prop) (h : V) (seeds : V → Prop) :
    levelOrbitGraftEncode E h seeds h = none := by
  classical
  rw [levelOrbitGraftEncode, dite_eq_left (rfl : h = h)]

theorem level_orbit_graft_encode_free {E : V → V → Prop} {h : V} {seeds : V → Prop}
    (f : LevelOrbitFreeLabel E h seeds) : levelOrbitGraftEncode E h seeds f.val = levelGraftFreeVertex f := by
  classical
  simp only [levelOrbitGraftEncode, dite_eq_right f.property.1, dite_eq_right f.property.2,
    levelGraftFreeVertex]

theorem level_orbit_graft_encode_cone {E : V → V → Prop} {h : V} {seeds : V → Prop}
    (flow : Flow E h) (x : LevelOrbitConeRoot E h seeds) (a : LevelConeContentVertex E h x.val) :
    levelOrbitGraftEncode E h seeds a.val = levelGraftConeVertex x a := by
  classical
  have covered : LevelOrbitConeCovered E h seeds a.val := ⟨x.val, x.property, a.property⟩
  rw [levelOrbitGraftEncode, dite_eq_right (level_orbit_covered_nonroot covered), dite_eq_left covered]
  apply congrArg (fun pair : Sigma (fun y : LevelOrbitConeRoot E h seeds => LevelConeContentVertex E h y.val) =>
    some (Sum.inl pair))
  apply level_orbit_graft_content_pair_ext
  · apply Subtype.ext
    exact level_maximal_orbit_cones_disjoint flow (Classical.choose_spec covered).1 x.property
      (Classical.choose_spec covered).2 a.property
  · rfl

theorem level_orbit_graft_encode_decode {E : V → V → Prop} {h : V} {seeds : V → Prop}
    (flow : Flow E h) (v : LevelOrbitGraftVertex E h seeds) :
    levelOrbitGraftEncode E h seeds (levelOrbitGraftDecode v) = v := by
  cases v with
  | none => exact level_orbit_graft_encode_root E h seeds
  | some v =>
      cases v with
      | inr f => exact level_orbit_graft_encode_free f
      | inl pair => exact level_orbit_graft_encode_cone flow pair.fst pair.snd

noncomputable def levelOrbitGraftLabels {E : V → V → Prop} {h : V} {seeds : V → Prop}
    (flow : Flow E h) : LabelIso V (LevelOrbitGraftVertex E h seeds) where
  forward := levelOrbitGraftEncode E h seeds
  backward := levelOrbitGraftDecode
  left_inverse := level_orbit_graft_decode_encode E h seeds
  right_inverse := level_orbit_graft_encode_decode flow

end ReducibleFlow.Formal

