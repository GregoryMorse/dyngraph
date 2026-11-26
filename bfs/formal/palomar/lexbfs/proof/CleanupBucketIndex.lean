module
public import CleanupBuckets

@[expose] public section

/-! Derive bucket indices from an actual maintained old position map.
The supplied remaining vertices may include old residue vertices; those
have no old position and produce no bucket write. -/
namespace DynamicLexBFS.CleanupBucketIndex
open CleanupBuckets
variable {α : Type} [DecidableEq α]

def key (position : PositionStore.Store α) (T : Nat) (v : α) : Option Nat :=
  (position v).map (fun p => p-T-1)

theorem key_value (position : PositionStore.Store α) (pre post : List α)
    (hp : PrefixVisited.Positions position (pre ++ post)) (v : α) (hv : v ∉ pre) :
    key position pre.length v = if v ∈ post then some (post.idxOf v) else none := by
  rw [key,hp v]
  by_cases ht : v ∈ post
  · have hmem : v ∈ pre ++ post := List.mem_append_right _ ht
    simp only [ite_eq_left hmem,Option.map_some,List.idxOf_append,ite_eq_right hv,ite_eq_left ht]
    congr 1
    omega
  · have hnot : v ∉ pre ++ post := by simpa only [List.mem_append,not_or] using And.intro hv ht
    simp only [ite_eq_right hnot,Option.map_none,ite_eq_right ht]

theorem key_some (position : PositionStore.Store α) (pre post : List α)
    (hp : PrefixVisited.Positions position (pre ++ post)) (hn : post.Nodup)
    (v : α) (hv : v ∉ pre) (i : Nat) :
    key position pre.length v = some i ↔ post[i]? = some v := by
  rw [key_value position pre post hp v hv]
  constructor
  · intro h
    split at h
    next hm =>
      have he := Option.some.inj h
      subst i
      have hlt := List.idxOf_lt_length_of_mem hm
      simp only [List.getElem?_eq_getElem hlt,List.getElem_idxOf]
    next => cases h
  · intro h
    have hm := List.mem_of_getElem? h
    have hlt := List.idxOf_lt_length_of_mem hm
    have hget : post[post.idxOf v]? = some v := by
      simp only [List.getElem?_eq_getElem hlt,List.getElem_idxOf]
    have he : post.idxOf v = i := (List.Nodup.getElem?_inj hlt hn).mp (hget.trans h.symm)
    simp only [ite_eq_left hm,he]

theorem unique_keys (position : PositionStore.Store α) (pre post xs : List α)
    (hp : PrefixVisited.Positions position (pre ++ post)) (hn : post.Nodup)
    (hx : ∀ v ∈ xs, v ∉ pre) : UniqueKeys (key position pre.length) xs := by
  intro v hv w hw i hvi hwi
  have hvget := (key_some position pre post hp hn v (hx v hv) i).mp hvi
  have hwget := (key_some position pre post hp hn w (hx w hw) i).mp hwi
  exact Option.some.inj (hvget.symm.trans hwget)

theorem filled_some (position : PositionStore.Store α) (pre post xs : List α) (keep : α → Bool)
    (hp : PrefixVisited.Positions position (pre ++ post)) (hn : (pre ++ post).Nodup)
    (hx : ∀ v ∈ xs, v ∉ pre) (hc : ∀ v ∈ post, v ∈ xs ↔ keep v = true)
    (i : Nat) (v : α) :
    (fill (key position pre.length) xs (fun _ => none)).1 i = some v ↔
      post[i]? = some v ∧ keep v = true := by
  have hpost := (List.nodup_append.mp hn).2.1
  rw [fill_lookup _ _ (unique_keys position pre post xs hp hpost hx)]
  constructor
  · rintro ⟨hmem,hkey⟩
    have hget := (key_some position pre post hp hpost v (hx v hmem) i).mp hkey
    exact ⟨hget,(hc v (List.mem_of_getElem? hget)).mp hmem⟩
  · rintro ⟨hget,hkeep⟩
    have hmem : v ∈ xs := (hc v (List.mem_of_getElem? hget)).mpr hkeep
    exact ⟨hmem,(key_some position pre post hp hpost v (hx v hmem) i).mpr hget⟩

theorem filled_value (position : PositionStore.Store α) (pre post xs : List α) (keep : α → Bool)
    (hp : PrefixVisited.Positions position (pre ++ post)) (hn : (pre ++ post).Nodup)
    (hx : ∀ v ∈ xs, v ∉ pre) (hc : ∀ v ∈ post, v ∈ xs ↔ keep v = true) :
    (fill (key position pre.length) xs (fun _ => none)).1 =
      fun i => (post[i]?).filter keep := by
  funext i
  have hh : ∀ v, (fill (key position pre.length) xs (fun _ => none)).1 i = some v ↔
      (post[i]?).filter keep = some v := by
    intro v
    rw [filled_some position pre post xs keep hp hn hx hc]
    cases hg : post[i]? with
    | none => simp [Option.filter]
    | some w =>
      by_cases he : w = v
      · subst w
        cases hk : keep v <;> simp [Option.filter,hk]
      · cases hk : keep w <;> simp [Option.filter,hk,he]
  cases hb : (fill (key position pre.length) xs (fun _ => none)).1 i with
  | none =>
    cases hf : (post[i]?).filter keep with
    | none => rfl
    | some v =>
      have hbad := (hh v).mpr hf
      rw [hb] at hbad
      cases hbad
  | some v => exact ((hh v).mp hb).symm

end DynamicLexBFS.CleanupBucketIndex
