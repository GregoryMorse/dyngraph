module
public import IndexedSplit

@[expose] public section


/-! Indexed ownership and ghost cell contents. The owner store is updated
at one vertex address. Member lists specify the representation relation;
they are not the implementation of owner lookup or movement. -/
namespace DynamicLexBFS.IndexedOwners
variable {α κ : Type} [DecidableEq α] [DecidableEq κ]

def Rep (owner : α → Option κ) (cells : κ → List α) : Prop :=
  ∀ v c, owner v = some c ↔ v ∈ cells c

def put (owner : α → Option κ) (v : α) (value : Option κ) : α → Option κ :=
  fun w => if w = v then value else owner w

def eraseMembers (cells : κ → List α) (c : κ) (v : α) : κ → List α :=
  fun k => if k = c then (cells c).erase v else cells k

def appendMembers (cells : κ → List α) (c : κ) (v : α) : κ → List α :=
  fun k => if k = c then cells c ++ [v] else cells k

omit [DecidableEq α] [DecidableEq κ] in
theorem distinct_cells (owner : α → Option κ) (cells : κ → List α)
    (hr : Rep owner cells) (c d : κ) (hd : c ≠ d) :
    ∀ v ∈ cells c, v ∉ cells d := by
  intro v hc hv
  exact hd (Option.some.inj (((hr v c).mpr hc).symm.trans ((hr v d).mpr hv)))

omit [DecidableEq α] [DecidableEq κ] in
theorem absent_iff (owner : α → Option κ) (cells : κ → List α)
    (hr : Rep owner cells) (v : α) : owner v = none ↔ ∀ c, v ∉ cells c := by
  constructor
  · intro hv c hc
    have he := (hr v c).mpr hc
    rw [hv] at he
    contradiction
  · intro hv
    cases he : owner v with
    | none => rfl
    | some c => exact False.elim (hv c ((hr v c).mp he))

theorem erase_rep (owner : α → Option κ) (cells : κ → List α) (c : κ) (v : α)
    (hr : Rep owner cells) (ho : owner v = some c) (hn : (cells c).Nodup) :
    Rep (put owner v none) (eraseMembers cells c v) := by
  intro w k
  by_cases hw : w = v
  · subst w
    by_cases hk : k = c
    · subst k
      simp [put, eraseMembers, hn.not_mem_erase]
    · have hm : v ∉ cells k := by
        intro hm
        exact hk (Option.some.inj (((hr v k).mpr hm).symm.trans ho))
      simp [put, eraseMembers, hk, hm]
  · by_cases hk : k = c
    · subst k
      simpa [put, eraseMembers, hn.mem_erase_iff, hw] using hr w c
    · simpa only [put, ite_eq_right hw, eraseMembers, ite_eq_right hk] using hr w k

theorem append_rep (owner : α → Option κ) (cells : κ → List α) (c : κ) (v : α)
    (hr : Rep owner cells) (ho : owner v = none) :
    Rep (put owner v (some c)) (appendMembers cells c v) := by
  intro w k
  have hv := (absent_iff owner cells hr v).mp ho
  by_cases hw : w = v
  · subst w
    by_cases hk : k = c
    · subst k
      simp [put, appendMembers]
    · simp [put, appendMembers, hk, Ne.symm hk, hv k]
  · by_cases hk : k = c
    · subst k
      simpa [put, appendMembers, hw] using hr w c
    · simpa only [put, ite_eq_right hw, appendMembers, ite_eq_right hk] using hr w k

omit [DecidableEq κ] in
theorem put_override (owner : α → Option κ) (v : α) (a b : Option κ) :
    put (put owner v a) v b = put owner v b := by
  funext w
  by_cases hw : w = v <;> simp [put, hw]

def moveMembers (cells : κ → List α) (source target : κ) (v : α) : κ → List α :=
  appendMembers (eraseMembers cells source v) target v

theorem move_rep (owner : α → Option κ) (cells : κ → List α) (source target : κ) (v : α)
    (hr : Rep owner cells) (ho : owner v = some source) (hn : (cells source).Nodup) :
    Rep (put owner v (some target)) (moveMembers cells source target v) := by
  have he := erase_rep owner cells source v hr ho hn
  have ha := append_rep (put owner v none) _ target v he (by simp [put])
  simpa only [moveMembers, put_override] using ha

theorem erase_nodup (cells : κ → List α) (source : κ) (v : α)
    (hn : ∀ c, (cells c).Nodup) : ∀ c, (eraseMembers cells source v c).Nodup := by
  intro c
  by_cases hc : c = source
  · subst c; simpa [eraseMembers] using List.Nodup.erase v (hn source)
  · simpa [eraseMembers, hc] using hn c

omit [DecidableEq α] in
theorem append_nodup (owner : α → Option κ) (cells : κ → List α) (target : κ) (v : α)
    (hr : Rep owner cells) (ho : owner v = none) (hn : ∀ c, (cells c).Nodup) :
    ∀ c, (appendMembers cells target v c).Nodup := by
  intro c
  by_cases hc : c = target
  · subst c
    have hv := (absent_iff owner cells hr v).mp ho target
    have ha : (cells target ++ [v]).Nodup := List.nodup_append.mpr
      ⟨hn target, by simp, fun a ha b hb he => hv
        ((he.trans (List.mem_singleton.mp hb)) ▸ ha)⟩
    simpa [appendMembers] using ha
  · simpa [appendMembers, hc] using hn c

theorem move_nodup (owner : α → Option κ) (cells : κ → List α) (source target : κ) (v : α)
    (hr : Rep owner cells) (ho : owner v = some source) (hn : ∀ c, (cells c).Nodup) :
    ∀ c, (moveMembers cells source target v c).Nodup :=
  append_nodup _ _ target v (erase_rep owner cells source v hr ho (hn source))
    (by simp [put]) (erase_nodup cells source v hn)

omit [DecidableEq κ] in
theorem untouched_owner (owner : α → Option κ) (v w : α) (value : Option κ)
    (hn : w ≠ v) : put owner v value w = owner w := by simp [put, hn]

end DynamicLexBFS.IndexedOwners
