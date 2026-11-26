module

public import Dom.Replay.Chain
public import Dom.Decremental.Cost
public import Dom.Decremental.TreeDec
public import Dom.Decremental.Final

/-! Every replay call is an instance of the decremental algorithms (round D06, obligation 2, part 4).

The generic theorems of `Dom.Decremental.*` take an arbitrary `Dec.Ctx`.  Here they are stated once for the
list of affected vertices of any context (`Dec.Ctx.alist`) and instantiated at the replay context
`Dec.Ctx.ofRem`: each call of the replay runs `SGL-ORIG`, `SGL-MON` or `SGL-TREE-MEET` on the graph pair
`G − R × P → G − R × (P ∪ A)` with the same termination, correctness, pop/act bounds and weighted cost as a
single-edge deletion, and its tree and J-edge update is exact. -/

namespace Dom

namespace Dec

public section

variable {n : Nat}

open Classical in
/-- The list of affected vertices of a context. -/
@[expose] noncomputable def Ctx.alist (C : Ctx n) : List (Fin n) :=
  (List.finRange n).filter fun c => decide (C.Aff c)

theorem Ctx.mem_alist (C : Ctx n) {c : Fin n} : c ∈ C.alist ↔ C.Aff c := by
  unfold Ctx.alist
  simp [List.mem_filter]

theorem Ctx.alist_nodup (C : Ctx n) : C.alist.Nodup := by
  unfold Ctx.alist
  exact (List.nodup_finRange n).filter _

/-- **`SGL-ORIG` on any context** is correct, terminating and has the polynomial pop bound. -/
theorem ctx_orig_dec (C : Ctx n) :
    ∃ (p c : Nat) (s' : WL.St (Fin n) (Option (Fin n → Prop))),
      WL.Run Le C.Fo C.alist (origRd C.alist) (initSt C.alist) p c s' ∧ (∀ i, ¬ s'.wl i) ∧
      (∀ w, C.Aff w → ∃ S, s'.val w = some S ∧ ∀ d, S d ↔ Dom C.G' C.r d w) ∧
      p ≤ C.alist.length * (n + 1) * (C.alist.length + 1) + C.alist.length := by
  have hidx : ∀ c, c ∈ C.alist ↔ C.Aff c := fun c => C.mem_alist
  obtain ⟨p, c, s', rn, he⟩ := Ctx.orig_total C _ hidx C.alist_nodup
  exact ⟨p, c, s', rn, he, fun w hw => Ctx.orig_correct C _ hidx C.alist_nodup rn he w hw,
    Ctx.orig_pops_le C _ hidx C.alist_nodup rn⟩

/-- **`SGL-MON` on any context.** -/
theorem ctx_mon_dec (C : Ctx n) :
    ∃ (p c : Nat) (s' : WL.St (Fin n) (Option (Fin n → Prop))),
      WL.Run Le C.Fo C.alist (C.monRd C.alist) (initSt C.alist) p c s' ∧ (∀ i, ¬ s'.wl i) ∧
      (∀ w, C.Aff w → ∃ S, s'.val w = some S ∧ ∀ d, S d ↔ Dom C.G' C.r d w) ∧
      p ≤ C.alist.length * (n + 1) * (C.alist.length + 1) + C.alist.length := by
  have hidx : ∀ c, c ∈ C.alist ↔ C.Aff c := fun c => C.mem_alist
  obtain ⟨p, c, s', rn, he⟩ := Ctx.mon_total (C := C) _ hidx C.alist_nodup
  exact ⟨p, c, s', rn, he, fun w hw => Ctx.mon_correct (C := C) _ hidx C.alist_nodup rn he w hw,
    Ctx.mon_pops_le (C := C) _ hidx C.alist_nodup rn⟩

/-- **`SGL-TREE-MEET` on any context:** termination, the act and pop bounds, and correctness of the final
parents. -/
theorem ctx_tree_dec (C : Ctx n) :
    (∃ (p a : Nat) (s' : TS n), TRun C (tinit C) p a s' ∧ ∀ i, ¬ s'.wl i) ∧
    (∀ (p a : Nat) (s' : TS n), TRun C (tinit C) p a s' →
      a ≤ C.alist.length * n ∧ p ≤ C.alist.length + C.edgesA C.alist * (n + 1)) ∧
    (∀ (p a : Nat) (s' : TS n), TRun C (tinit C) p a s' → (∀ i, ¬ s'.wl i) →
      ∀ c, C.Aff c → IDom C.G' C.r (s'.par c) c) := by
  have hidx : ∀ c, c ∈ C.alist ↔ C.Aff c := fun c => C.mem_alist
  exact ⟨(Ctx.tree_dec hidx C.alist_nodup).1, fun _ _ _ rn => Ctx.tree_bounds_pair hidx C.alist_nodup rn,
    (Ctx.tree_dec hidx C.alist_nodup).2.2⟩

/-- **Weighted cost of `SGL-ORIG` on any context.** -/
theorem ctx_orig_cost (C : Ctx n) {Δ : Nat} (hΔ : ∀ w ∈ C.alist, C.indeg w ≤ Δ) {p c : Nat}
    {s' : WL.St (Fin n) (Option (Fin n → Prop))}
    (rn : WL.Run Le C.Fo C.alist (origRd C.alist) (initSt C.alist) p c s') :
    ∃ k, WL.CRun Le C.Fo C.alist (origRd C.alist) C.popCost (fun _ => C.alist.length)
        (initSt C.alist) p c k s' ∧
      k ≤ (C.alist.length * (n + 1) * (C.alist.length + 1) + C.alist.length) * ((Δ + 1) * (n + 1)) +
        C.alist.length * (n + 1) * C.alist.length :=
  Ctx.orig_cost C _ (fun _ => C.mem_alist) C.alist_nodup hΔ rn

/-- **Weighted cost of `SGL-MON` on any context.** -/
theorem ctx_mon_cost (C : Ctx n) {Δ : Nat} (hΔ : ∀ w ∈ C.alist, C.indeg w ≤ Δ) {p c : Nat}
    {s' : WL.St (Fin n) (Option (Fin n → Prop))}
    (rn : WL.Run Le C.Fo C.alist (C.monRd C.alist) (initSt C.alist) p c s') :
    ∃ k, WL.CRun Le C.Fo C.alist (C.monRd C.alist) C.popCost (C.monCost C.alist)
        (initSt C.alist) p c k s' ∧
      k ≤ (C.alist.length * (n + 1) * (C.alist.length + 1) + C.alist.length) * ((Δ + 1) * (n + 1)) +
        C.alist.length * (n + 1) * (C.alist.length * (n + 1)) :=
  Ctx.mon_cost C _ (fun _ => C.mem_alist) C.alist_nodup hΔ rn

/-- **The tree and J-edge update on any context** is exact, whatever computed the new immediate dominators. -/
theorem ctx_final_update (C : Ctx n) :
    ∃ np : Fin n → Fin n, (∀ c, C.Aff c → IDom C.G' C.r (np c) c) ∧
      ∀ {q w : Fin n}, Reach C.G C.r w → w ≠ C.r →
        (IDom C.G' C.r q w ↔ q = C.newPar np w) ∧
        (JEdge C.G' C.r q w ↔
          (JEdge C.G C.r q w ∧ C.G' q w ∧ q ≠ C.newPar np w) ∨
          (C.G' q w ∧ Reach C.G C.r q ∧ q = opar C.G C.r w ∧ opar C.G C.r w ≠ C.newPar np w)) := by
  obtain ⟨np, hnp⟩ := Ctx.exists_np (C := C)
  exact ⟨np, hnp, fun hw hwr => ⟨Ctx.new_idom hnp hw hwr, Ctx.new_jedge hnp hw hwr⟩⟩

end

end Dec

end Dom
