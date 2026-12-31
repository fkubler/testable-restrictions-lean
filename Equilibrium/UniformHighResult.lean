import Equilibrium.UniformHighSizes

/-! Common Bernoulli rationalization and extraction at relative prices
two and ten, valid for every explicit numbering of the literals. -/
namespace Equilibrium.ThreeAgents.UniformHigh
noncomputable section
open Expanded CommonBeliefs Certificates
open UniformPair (Numbering)
open Verifier (price price_pos permutation MonotoneSecond sum_slots bill_eq
  weights weighted individual_reverse fromSAT convert_iff)

variable {X C : Type} (F : Formula X C)
  [Fintype X] [Fintype C] [Numbering X C] (E : Type) [Fintype E]

private theorem recover_scaled {U : (Person ⊕ E) → Bundle → ℝ}
    (h : AtScale F UniformPair.code E (scale E) U) : Satisfiable F := by
  have hh := change_units F UniformPair.code E (tiny_pos E)
    (div_mul_cancel₀ 1 (scale_pos E).ne') h
  exact Expanded.recover F UniformPair.code E ((at_one F UniformPair.code E _).mp hh)

private theorem realize_scaled (h : Satisfiable F) :
    ∃ u, Bernoulli u ∧ AtScale F UniformPair.code E (scale E) (common E u) := by
  obtain ⟨v,hv⟩ := h
  choose pick works using hv
  obtain ⟨u,hu,ok⟩ := Expanded.realize F UniformPair.code E v pick works
    Numbering.pos Numbering.inj (Fintype.card (Lit X C)) Numbering.bound
  have hh := change_units F UniformPair.code E (scale_pos E) (mul_one _)
    ((at_one F UniformPair.code E _).mpr ok)
  exact ⟨fun z => u (z / scale E),rescale_index hu (scale_pos E),hh⟩

def Market (U : (Person ⊕ E) → Bundle → ℝ) :=
  MonotoneSecond E U ∧ ∃ x : Plan (Person ⊕ E) (Date X C) Bool,
    Certificates.Clears (stock F E) x ∧ Budget price (some (money F E)) x ∧
    ∀ h t, ∀ z : Bundle, (∀ g, 0 ≤ z g) → cost t z ≤ (money F E h t : ℝ) →
      U h z ≤ U h (x h t)

theorem market_iff (U : (Person ⊕ E) → Bundle → ℝ) :
    Market F E U ↔ AtScale F UniformPair.code E (scale E) U := by
  constructor
  · rintro ⟨inc,z,⟨nn,clear⟩,hb,ho⟩
    have bill (h t) : cost t (z h t) = (money F E h t : ℝ) := (bill_eq t _).symm.trans (hb h t)
    refine ⟨inc, fun t i => z (.inl (who F t i)) t, fun t i => z (.inr i) t,
      fun t i => nn _ _,fun t i => nn _ _,?_,?_,?_,?_,?_,?_⟩
    · exact fun t i => (bill _ _).trans (pay_main F E t i)
    · exact fun t i => (bill _ _).trans (pay_extra F E t i)
    · intro t
      rw [← sum_slots,clear,stock_eq]
      rfl
    · intro t
      rw [← sum_slots,clear,stock_eq]
      rfl
    · exact fun t i y hy le => ho _ _ y hy (le.trans_eq (pay_main F E t i).symm)
    · exact fun t i y hy le => ho _ _ y hy (le.trans_eq (pay_extra F E t i).symm)
  · rintro ⟨inc,x,y,nx,ny,bx,by',cx,cy,ox,oy⟩
    let z : Plan (Person ⊕ E) (Date X C) Bool :=
      fun h t => Sum.elim (fun a => x t ((permutation F t).symm a)) (y t) h
    have zx (t i) : z (.inl (who F t i)) t = x t i := by
      change z (.inl (permutation F t i)) t = x t i
      simp [z]
    have zy (t i) : z (.inr i) t = y t i := rfl
    refine ⟨inc,z,⟨?_,?_⟩,?_,?_⟩
    · rintro (a|a) t
      · exact nx t ((permutation F t).symm a)
      · exact ny t a
    · intro t i
      rw [sum_slots F E,zx,zx,zx,stock_eq]
      cases i
      · exact cx t
      · exact cy t
    · rintro (a|a) t
      · obtain ⟨i,rfl⟩ := (assignment F t).2 a
        rw [bill_eq,zx,pay_main]
        exact bx t i
      · rw [bill_eq,zy,pay_extra]
        exact by' t a
    · rintro (a|a) t
      · obtain ⟨i,rfl⟩ := (assignment F t).2 a
        rw [zx,pay_main]
        exact ox t i
      · rw [zy,pay_extra]
        exact oy t a


theorem signed_separable (eu strict : Bool) :
    Satisfiable F ↔ Separable price (stock F E) (money F E) (weights eu) eu strict := by
  constructor
  · intro h
    obtain ⟨u,hu,h⟩ := realize_scaled F E h
    obtain ⟨_,x,hx,hb,ho⟩ := (market_iff F E _).mpr h
    refine ⟨x,hx,hb,fun h => ?_⟩
    have hopt (t) :
        Optimal (reals price t) (reals (weights eu) t) (x h t) (fun _ => u) := by
      apply (weighted (x h) (fun _ => u) eu t).mpr
      intro y hy le
      rw [← bill_eq t (x h t),hb h t] at le
      exact ho h t y hy le
    have hu' : IncreasingConcave u := ⟨hu.1,hu.2.1,hu.2.2.concaveOn⟩
    cases eu <;> cases strict
    · exact ⟨fun _ => u,fun _ => hu',hopt⟩
    · exact ⟨fun _ => u,fun _ => hu,hopt⟩
    · exact ⟨u,hu',hopt⟩
    · exact ⟨u,hu,hopt⟩
  · rintro ⟨x,hx,hb,ho⟩
    choose u inc opt using fun h => individual_reverse (x h) eu strict (ho h)
    let U (h : Person ⊕ E) (y : Bundle) := u h false (y false) + u h true (y true)
    apply recover_scaled F E (U := U)
    apply (market_iff F E U).mp
    refine ⟨?_,x,hx,hb,?_⟩
    · intro h y hy z le lt
      exact add_lt_add_of_le_of_lt
        ((inc h false).monotoneOn (hy false) ((hy false).trans (le false)) (le false))
        (inc h true (hy true) ((hy true).trans (le true)) lt)
    · intro h t y hy le
      apply (weighted (x h) (u h) eu t).mp (opt h t) y hy
      rw [← bill_eq t (x h t),hb h t]
      exact le


theorem sat_separable (G : C → Reductions.Pos → X × Bool) (k : ℕ) (eu strict : Bool) :
    Reductions.Selection.ThreeSAT G ↔
      Separable price (stock (fromSAT G) (Fin k)) (money (fromSAT G) (Fin k))
        (weights eu) eu strict :=
  (convert_iff G).trans (signed_separable _ _ _ _)

end
end Equilibrium.ThreeAgents.UniformHigh
