module
public import ComponentCut

@[expose] public section

/-! Both directions of undirected component concatenation. Classical validity
uses label maximality; each block is an existing complete RootedOrder. -/
namespace DynamicLexBFS.ComponentOrders
open Completion ClassicalLabels ComponentCut RootedLabels
variable {α : Type} [DecidableEq α]

def ComponentOrders (E : α → α → Bool) (blocks : List (List α)) : Prop :=
  ∀ block ∈ blocks, ∃ r, RootedOrder E r block block

theorem decompose (E : α → α → Bool) (hs : Symmetric E)
    (order : List α) (hc : Closed E order) (hn : order.Nodup)
    (hl : Labels E [] order) :
    ∃ blocks, blocks.flatten = order ∧ ComponentOrders E blocks := by
  have go : ∀ n, ∀ xs : List α, xs.length = n → Closed E xs → xs.Nodup →
      Labels E [] xs → ∃ blocks, blocks.flatten = xs ∧ ComponentOrders E blocks := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro xs hlen hclosed hnodup hlabels
      cases xs with
      | nil => exact ⟨[], rfl, by simp [ComponentOrders]⟩
      | cons r tail =>
        obtain ⟨C, D, hj, hhead, hcoverage, hC, hD, hclosedD, hlt⟩ :=
          component_split E r tail hs hclosed hnodup hlabels
        have hnd : (C ++ D).Nodup := by rw [hj]; exact hnodup
        have hsmall : D.length < n := by omega
        obtain ⟨blocks, hflat, hblocks⟩ :=
          ih D.length hsmall D rfl hclosedD (List.nodup_append.mp hnd).2.1 hD
        refine ⟨C :: blocks, ?_, ?_⟩
        · simp only [List.flatten_cons, hflat, hj]
        · intro block hb
          rcases List.mem_cons.mp hb with hb | hb
          · subst block
            exact ⟨r, rooted_of_labels E r C hhead (List.nodup_append.mp hnd).1 hcoverage hC⟩
          · exact hblocks block hb
  exact go order.length order rfl hc hn hl

theorem concatenate (E : α → α → Bool) (blocks : List (List α))
    (hn : blocks.flatten.Nodup) (hb : ComponentOrders E blocks) :
    Labels E [] blocks.flatten := by
  induction blocks with
  | nil => trivial
  | cons C blocks ih =>
    have hnd : (C ++ blocks.flatten).Nodup := hn
    obtain ⟨r, hr⟩ := hb C (by simp)
    have hC := rooted_labels E r C hr
    have hD := ih (List.nodup_append.mp hnd).2.1
      (fun block hblock => hb block (by simp [hblock]))
    have hz : ∀ p ∈ C, ∀ w ∈ blocks.flatten, E p w = false := by
      intro p hp w hw
      cases he : E p w with
      | false => rfl
      | true =>
        have hwp := (hr.2.2.1 w).mp (.step ((hr.2.2.1 p).mpr hp) he)
        exact False.elim ((List.nodup_append.mp hnd).2.2 w hwp w hw rfl)
    have htail : Labels E ([] ++ C) blocks.flatten := by
      have h := (zero_prefix E C [] blocks.flatten hz).mpr hD
      simpa using h
    exact append_of_zero E [] C blocks.flatten hC htail (by simpa using hz)

theorem component_concatenation (E : α → α → Bool) (V order : List α)
    (hs : Symmetric E) (hc : Closed E V) (hn : V.Nodup) :
    ClassicalOrder E V order ↔ order.Perm V ∧
      ∃ blocks, blocks.flatten = order ∧ ComponentOrders E blocks := by
  constructor
  · rintro ⟨hp, hl⟩
    have hclosed : Closed E order := by
      intro u hu v huv
      exact hp.mem_iff.mpr (hc u (hp.mem_iff.mp hu) v huv)
    exact ⟨hp, decompose E hs order hclosed (hp.symm.nodup hn) hl⟩
  · rintro ⟨hp, blocks, hflat, hblocks⟩
    refine ⟨hp, ?_⟩
    rw [← hflat]
    apply concatenate E blocks
    · rw [hflat]
      exact hp.symm.nodup hn
    · exact hblocks

theorem reorder_components (E : α → α → Bool) (blocks reordered : List (List α))
    (hp : blocks.Perm reordered) (hn : blocks.flatten.Nodup)
    (hb : ComponentOrders E blocks) :
    ClassicalOrder E blocks.flatten reordered.flatten := by
  refine ⟨hp.flatten.symm, concatenate E reordered (hp.flatten.nodup hn) ?_⟩
  intro block hblock
  exact hb block (hp.mem_iff.mpr hblock)

end DynamicLexBFS.ComponentOrders
