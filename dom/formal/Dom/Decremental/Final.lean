module

public import Dom.Decremental.TreeDec
public import Dom.Inc.DJ

/-! The final tree and J-edge update of a decremental call (round D09, closing obligation 4).

After the loop has computed the new immediate dominator `np w` of every affected `w`, the algorithm rewrites the
dominator tree and the J-edges (lines 250-253 of `dominators.py`, lines 288-296 for `SGL-ORIG`/`SGL-MON`).
This file proves that the rewrite is exact, independently of the loop that computed `np`:

* `unaff_idom` -- an unaffected reachable non-root vertex keeps its immediate dominator;
* `new_idom` -- the new immediate dominator of a reachable non-root `w` is `newPar np w` (`np w` if `w` is
  affected, the old immediate dominator otherwise);
* `new_jedge` -- the new J-edge relation is the old one without the deleted edge and without the edges that
  became tree edges, plus the old tree edge `(opar w, w)` of every vertex whose parent changed;
* `exists_np` -- the function `np` exists whatever algorithm computed it.

`sgl_tree_final` instantiates this with the live parent of a finished `SGL-TREE` run, and `sgl_final_update`
with the immediate dominators extracted from the final sets of `SGL-ORIG`/`SGL-MON`. -/

namespace Dom

namespace Dec

public section

variable {n : Nat}

open Classical in
/-- The new parent function: the computed `np` on affected vertices, the old immediate dominator elsewhere. -/
@[expose] noncomputable def Ctx.newPar (C : Ctx n) (np : Fin n → Fin n) (v : Fin n) : Fin n :=
  if C.Aff v then np v else opar C.G C.r v

namespace Ctx

variable {C : Ctx n}

theorem reach_iff {q : Fin n} : Reach C.G' C.r q ↔ Reach C.G C.r q :=
  ⟨reachG_of_G', reachG'_of_G⟩

/-- **An unaffected reachable non-root vertex keeps its immediate dominator.**  Algorithm independent: from the
true dominator sets `Tgt`, whose term for a vertex below an affected child `c` is its old internal chain
joined with the new chain of `c`. -/
theorem unaff_idom {q : Fin n} (hA : ¬ C.Aff q) (hq : Reach C.G' C.r q) (hqr : q ≠ C.r) :
    IDom C.G' C.r (opar C.G C.r q) q := by
  have hqG := reachG_of_G' hq
  have hi := opar_idom' hqG hqr
  have hp : Reach C.G' C.r (opar C.G C.r q) := reachG'_of_G hi.2.1.reach_left
  have hdq : ∀ d, Dom C.G C.r d q ↔ d = q ∨ Dom C.G C.r d (opar C.G C.r q) :=
    fun d => dom_opar_iff hqr hqG
  have hch : ∀ d, Dom C.G' C.r d q ↔ d = q ∨ Dom C.G' C.r d (opar C.G C.r q) := by
    intro d
    rw [← ext_tgt hq, ← ext_tgt hp]
    unfold Ctx.Ext
    cases ht : C.top q with
    | none =>
      have htp : C.top (opar C.G C.r q) = none := by
        cases htp : C.top (opar C.G C.r q) with
        | none => rfl
        | some c =>
          obtain ⟨hc, hcp⟩ := (C.top_spec _ c).mp htp
          have := (C.top_spec q c).mpr ⟨hc, dom_trans hcp hi.2.1⟩
          rw [ht] at this
          cases this
      rw [htp]
      exact hdq d
    | some c =>
      obtain ⟨hc, hcq⟩ := (C.top_spec q c).mp ht
      have hcne : c ≠ q := fun e => hA (e ▸ hc)
      have hcp : Dom C.G C.r c (opar C.G C.r q) := ((hdq c).mp hcq).resolve_left hcne
      have htp : C.top (opar C.G C.r q) = some c := (C.top_spec _ c).mpr ⟨hc, hcp⟩
      rw [htp]
      dsimp only
      rw [hdq d]
      constructor
      · rintro (⟨h1, rfl | h2⟩ | h1)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr h1)
      · rintro (rfl | ⟨h1, h2⟩ | h1)
        · exact Or.inl ⟨hcq, Or.inl rfl⟩
        · exact Or.inl ⟨h1, Or.inr h2⟩
        · exact Or.inr h1
  refine ⟨hi.1, ?_, ?_⟩
  · exact (hch _).mpr (Or.inr (dom_self hp))
  · intro e hne hd
    exact ((hch e).mp hd).resolve_left hne

/-- **The new tree.**  Given the computed immediate dominators `np` of the affected vertices, the new immediate
dominator of a reachable non-root `w` is `np w` if `w` is affected and its old immediate dominator otherwise. -/
theorem new_idom {np : Fin n → Fin n} (hnp : ∀ c, C.Aff c → IDom C.G' C.r (np c) c) {p w : Fin n}
    (hw : Reach C.G C.r w) (hwr : w ≠ C.r) : IDom C.G' C.r p w ↔ p = C.newPar np w := by
  have h : IDom C.G' C.r (C.newPar np w) w := by
    unfold Ctx.newPar
    by_cases hA : C.Aff w
    · simp only [hA, ↓reduceIte]; exact hnp w hA
    · simp only [hA, ↓reduceIte]; exact unaff_idom hA (reachG'_of_G hw) hwr
  exact ⟨fun h' => idom_unique h' h, fun e => e ▸ h⟩

/-- **The new J-edges** (lines 250-253 of `dominators.py`).  For a reachable non-root `w`, `(p, w)` is a J-edge
after the deletion iff either it was a J-edge before, is not a deleted edge and is not the new tree edge,
or it is the old tree edge `(opar w, w)` of a vertex whose parent changed and it is still an edge. -/
theorem new_jedge {np : Fin n → Fin n} (hnp : ∀ c, C.Aff c → IDom C.G' C.r (np c) c) {p w : Fin n}
    (hw : Reach C.G C.r w) (hwr : w ≠ C.r) :
    JEdge C.G' C.r p w ↔
      (JEdge C.G C.r p w ∧ C.G' p w ∧ p ≠ C.newPar np w) ∨
      (C.G' p w ∧ Reach C.G C.r p ∧ p = opar C.G C.r w ∧ opar C.G C.r w ≠ C.newPar np w) := by
  have hold : IDom C.G C.r p w ↔ p = opar C.G C.r w :=
    ⟨fun h => idom_unique h (opar_idom' hw hwr), fun h => h ▸ opar_idom' hw hwr⟩
  unfold JEdge
  rw [new_idom hnp hw hwr, hold, reach_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hp : p = opar C.G C.r w
    · exact Or.inr ⟨h1, h2, hp, fun e => h3 (hp.trans e)⟩
    · exact Or.inl ⟨⟨C.hsub _ _ h1, h2, hp⟩, h1, h3⟩
  · rintro (⟨⟨_, h2, _⟩, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨h3, h2, h4⟩
    · exact ⟨h1, h2, fun e => h4 (h3.symm.trans e)⟩

/-- Every affected vertex has a new immediate dominator: the function `np` exists whatever algorithm computed
it. -/
theorem exists_np : ∃ np : Fin n → Fin n, ∀ c, C.Aff c → IDom C.G' C.r (np c) c := by
  have : ∀ c, ∃ d, C.Aff c → IDom C.G' C.r d c := by
    intro c
    by_cases hA : C.Aff c
    · obtain ⟨d, hd⟩ := idom_exists (aff_reach' hA) (kid_ne_root (C.hAff c hA))
      exact ⟨d, fun _ => hd⟩
    · exact ⟨c, fun h => absurd h hA⟩
  exact ⟨fun c => Classical.choose (this c), fun c hA => Classical.choose_spec (this c) hA⟩

end Ctx

end

end Dec

/-! ### The deletion algorithms: the whole call -/

public section

variable {n : Nat} {G : Graph n} {r y z : Fin n}

/-- **The whole `SGL-TREE` call: the tree and J-edge update is exact.**  After deleting `(x, y)` with
`z = idom y` and `y` still reachable, every run of the loop that empties the worklist (some run does, and every
run is bounded, `sgl_tree_dec`) leaves a live parent `lp s'` that is the new immediate dominator of every
reachable non-root `w`, and the J-edge relation is repaired as in `Ctx.new_jedge`. -/
theorem sgl_tree_final (x : Fin n) (hy : IDom G r z y) (hy' : Reach (G.del x y) r y)
    {p a : Nat} {s' : Dec.TS n}
    (run : Dec.TRun (Dec.Ctx.ofDel x hy hy') (Dec.tinit (Dec.Ctx.ofDel x hy hy')) p a s')
    (he : ∀ i, ¬ s'.wl i) {q w : Fin n} (hw : Reach G r w) (hwr : w ≠ r) :
    (IDom (G.del x y) r q w ↔ q = (Dec.Ctx.ofDel x hy hy').lp s' w) ∧
    (JEdge (G.del x y) r q w ↔
      (JEdge G r q w ∧ (G.del x y) q w ∧ q ≠ (Dec.Ctx.ofDel x hy hy').lp s' w) ∨
      ((G.del x y) q w ∧ Reach G r q ∧ q = Dec.opar G r w ∧
        Dec.opar G r w ≠ (Dec.Ctx.ofDel x hy hy').lp s' w)) := by
  have hI := Dec.Ctx.trun_inv (C := Dec.Ctx.ofDel x hy hy') Dec.Ctx.tinv_init run
  have hnp := (Dec.Ctx.tree_final hI he).2.2
  exact ⟨Dec.Ctx.new_idom hnp hw hwr, Dec.Ctx.new_jedge hnp hw hwr⟩

/-- **The update is exact for `SGL-ORIG` and `SGL-MON` as well:** whatever computed the new immediate
dominators `np` of the affected vertices (their final dominator sets determine them uniquely), the tree and the
J-edge relation are repaired exactly as in `Ctx.new_jedge`. -/
theorem sgl_final_update (x : Fin n) (hy : IDom G r z y) (hy' : Reach (G.del x y) r y) :
    ∃ np : Fin n → Fin n,
      (∀ c, (Idf G r y c ∧ sdomCnt G r c = sdomCnt G r y) → IDom (G.del x y) r (np c) c) ∧
      ∀ {q w : Fin n}, Reach G r w → w ≠ r →
        (IDom (G.del x y) r q w ↔ q = (Dec.Ctx.ofDel x hy hy').newPar np w) ∧
        (JEdge (G.del x y) r q w ↔
          (JEdge G r q w ∧ (G.del x y) q w ∧ q ≠ (Dec.Ctx.ofDel x hy hy').newPar np w) ∨
          ((G.del x y) q w ∧ Reach G r q ∧ q = Dec.opar G r w ∧
            Dec.opar G r w ≠ (Dec.Ctx.ofDel x hy hy').newPar np w)) := by
  obtain ⟨np, hnp⟩ := Dec.Ctx.exists_np (C := Dec.Ctx.ofDel x hy hy')
  exact ⟨np, hnp, fun hw hwr => ⟨Dec.Ctx.new_idom hnp hw hwr, Dec.Ctx.new_jedge hnp hw hwr⟩⟩

end

end Dom
