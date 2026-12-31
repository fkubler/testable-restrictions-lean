import Equilibrium.UniformHigh

/-! Integer bounds for the common-index economy with a computable labeling. -/
namespace Equilibrium.ThreeAgents.UniformHigh
noncomputable section
open Expanded Certificates Fintype
open Verifier (Small cap sizes price price_eq weights)
open UniformPair (Numbering)

variable {X C : Type} (F : Formula X C) [Fintype X] [Fintype C] [Numbering X C]

private theorem base_bound (l : Lit X C) :
    300 ≤ base UniformPair.code l ∧ base UniformPair.code l ≤ B X C ∧ Whole (base UniformPair.code l) := by
  have h : (1:ℝ) ≤ UniformPair.code l := by exact_mod_cast (show 1 ≤ UniformPair.code l from Numbering.pos l)
  have g : (UniformPair.code l : ℝ) ≤ Fintype.card (Lit X C) := by exact_mod_cast Numbering.bound l
  unfold base B
  exact ⟨by linarith, by linarith,300*(UniformPair.code l : ℤ),by push_cast; rfl⟩

private theorem start_bound (t : Date X C) (i : Person) :
    0 ≤ start F UniformPair.code t i ∧ start F UniformPair.code t i ≤ B X C ∧ Whole (start F UniformPair.code t i) := by
  unfold start
  cases label F t i with
  | none => exact ⟨le_rfl,by unfold B; positivity,0,by norm_num⟩
  | some l =>
    obtain ⟨a,b,c⟩ := base_bound l
    exact ⟨by linarith,b,c⟩

private theorem first_active (t : Date X C) : 300 ≤ start F UniformPair.code t 0 := by
  rcases t with (z|i|⟨i,j⟩)
  · exact (base_bound (z,true)).1
  · exact (base_bound (.inr (i,0),true)).1
  · exact (base_bound (old F i j)).1

private theorem excess_bound (t : Date X C) (i : Person) :
    7 ≤ income F UniformPair.code t i - q t * start F UniformPair.code t i ∧
    income F UniformPair.code t i - q t * start F UniformPair.code t i ≤ B X C + 150 ∧ Whole (income F UniformPair.code t i) := by
  unfold income start
  cases label F t i with
  | none =>
    have b : 0 ≤ B X C := by unfold B; positivity
    cases cl t
    · exact ⟨by simp, by simp; linarith,7,by norm_num⟩
    · exact ⟨by norm_num,by simp; linarith,14,by norm_num⟩
  | some l =>
    obtain ⟨a,b,c⟩ := base_bound l
    dsimp only
    exact ⟨by linarith,by linarith,
      ((q_bound t).2.2.mul c).add (c.add ⟨150,by norm_num⟩)⟩

private theorem first_bound (t : Date X C) : Expanded.Bound (limit X C) (W F UniformPair.code t) := by
  have b : 0 ≤ B X C := by unfold B; positivity
  obtain ⟨_,i,s⟩ := start_bound F t 0
  obtain ⟨j,l,n⟩ := start_bound F t 1
  obtain ⟨o,p,r⟩ := start_bound F t 2
  obtain ⟨d,e,f⟩ := gap_bound t
  unfold limit W
  exact ⟨by linarith [first_active F t],by linarith,((s.add n).add r).add f⟩

private theorem orig_income_bound (t : Date X C) (i : Person) :
    Expanded.Bound (limit X C) (income F UniformPair.code t i) := by
  have b : 0 ≤ B X C := by unfold B; positivity
  obtain ⟨x,y,_⟩ := start_bound F t i
  obtain ⟨p,q',_⟩ := q_bound t
  obtain ⟨a,c,d⟩ := excess_bound F t i
  unfold limit
  exact ⟨by linarith [mul_nonneg p.le x],by linarith [mul_le_mul q' y x (by norm_num)],d⟩

private theorem second_bound (t : Date X C) : Expanded.Bound (limit X C) (V F UniformPair.code t) := by
  have b : 0 ≤ B X C := by unfold B; positivity
  obtain ⟨i,j,x⟩ := excess_bound F t 0
  obtain ⟨k',l,y⟩ := excess_bound F t 1
  obtain ⟨o,p,z⟩ := excess_bound F t 2
  obtain ⟨a,c,d⟩ := q_bound t
  obtain ⟨u,v,_⟩ := gap_bound t
  have lo : -10 ≤ q t * gap t := by linarith [mul_le_mul_of_nonneg_left u a.le]
  have hi : q t * gap t ≤ 20 := by linarith [mul_le_mul_of_nonneg_left v a.le]
  unfold limit V
  refine ⟨?_,?_,((x.add y).add z).sub (d.mul (first_bound F t).2.2)⟩ <;>
    unfold W <;> linarith


variable (E : Type) [Fintype E]

private theorem integer_data (t : Date X C) (i : Person) :
    Expanded.Bound 10 (q t) ∧
    Expanded.Bound (scale E * limit X C) (scale E * income F UniformPair.code t i) ∧
    Expanded.Bound 14 (scale E * smallIncome E t) ∧
    Expanded.Bound (scale E * limit X C + (Fintype.card E : ℝ) * 4) (scale E * W' F UniformPair.code E t) ∧
    Expanded.Bound (scale E * limit X C + (Fintype.card E : ℝ) * 4) (scale E * V' F UniformPair.code E t) := by
  have h := orig_income_bound F t i
  refine ⟨q_bound t,⟨mul_pos (scale_pos E) h.1,
      mul_le_mul_of_nonneg_left h.2.1 (scale_pos E).le,(scale_whole E).mul h.2.2⟩,
    ?_,expanded_bound E t false (first_bound F t),expanded_bound E t true (second_bound F t)⟩
  rw [small_scaled]
  split
  · exact ⟨by norm_num,le_rfl,14,by norm_num⟩
  · exact ⟨by norm_num,by norm_num,7,by norm_num⟩


private theorem to_small {u : ℕ} {z : ℚ} {q : ℝ} (hb : Expanded.Bound q (z:ℝ))
    (le : q ≤ u) : Small u z := by
  obtain ⟨hz,hq,i,hi⟩ := hb
  have hp : (0 : ℝ) < i := hz.trans_eq hi.symm
  have hu : (i : ℝ) ≤ u := hi.trans_le (hq.trans le)
  have pi : 0 < i := by exact_mod_cast hp
  have ui : i ≤ u := by exact_mod_cast hu
  have eq : (i : ℚ) = z := by exact_mod_cast hi
  refine ⟨i.toNat,by omega,by omega,?_⟩
  rw [← eq,← Int.cast_natCast,Int.toNat_of_nonneg pi.le]

theorem data (t : Date X C) (i : Bool) (h : Person ⊕ E) :
    let u := cap (card X) (card C) (card E)
    Small u (price t i) ∧ Small u (stock F E t i) ∧ Small u (money F E h t) := by
  intro u
  have eq : (u : ℝ) = _ := (sizes X C E).2.2
  obtain ⟨hq,_,hs,hw,hv⟩ := integer_data F E t 0
  have a : 0 ≤ scale E * limit X C := by unfold scale limit B; positivity
  have b : 0 ≤ (card E : ℝ) * 4 := by positivity
  refine ⟨?_,?_,?_⟩
  · have hq' : Expanded.Bound 10 (price t i : ℝ) := by
      cases i
      · rw [price_eq]
        exact hq
      · exact ⟨by norm_num [price], by norm_num [price], 1, by norm_num [price]⟩
    exact to_small hq' (by linarith)
  · have hw' : Expanded.Bound (scale E * limit X C + (card E : ℝ) * 4)
        (stock F E t i : ℝ) := by
      change Expanded.Bound _ (reals (stock F E) t i)
      rw [stock_eq]
      cases i
      · exact hw
      · exact hv
    exact to_small hw' (by linarith)
  · cases h with
    | inl i =>
      obtain ⟨j,rfl⟩ := (assignment F t).2 i
      have hh := (integer_data F E t j).2.1
      rw [← pay_main] at hh
      exact to_small hh (by linarith)
    | inr i =>
      rw [← pay_extra F E t i] at hs
      exact to_small hs (by linarith)


theorem widths (eu : Bool) :
    let d := cap (card X) (card C) (card E)
    InputWidth d (price (X := X) (C := C)) ∧ InputWidth d (stock F E) ∧
      InputWidth d (money F E) ∧ InputWidth d (weights (X := X) (C := C) eu) := by
  intro d
  refine ⟨fun t i => (data F E t i (.inl 0)).1.width,
    fun t i => (data F E t i (.inl 0)).2.1.width,
    fun h t => (data F E t false h).2.2.width,fun t i => ?_⟩
  apply Width.mono (d := 2) _ (by unfold d cap; omega)
  cases eu
  · exact Width.one (by decide)
  · exact ⟨1,2,by norm_num,by decide,by decide,by norm_num [weights]⟩

end
end Equilibrium.ThreeAgents.UniformHigh
