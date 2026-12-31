import Equilibrium.UniformPair

/-!
# Integral bounds for the restricted price pair

The second stock is a sum of three residual incomes less the cost of
the first-stock adjustment. Each residual is at least three, and the
adjustment costs at most four. The same polynomial cap as in the
unrestricted-price construction suffices, including extra agents.
-/

namespace Equilibrium.ThreeAgents.UniformPair
noncomputable section
open Expanded Certificates Fintype
open Verifier (Small cap)

variable {X C : Type} (F : Formula X C)

private theorem pair_price_bound (t : Date X C) (i : Bool) :
    Expanded.Bound 2 (price t i : ℝ) := by
  unfold price
  split_ifs
  · exact ⟨by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, 1, by norm_num⟩

variable [Fintype X] [Fintype C] [Numbering X C]

private theorem base_bound (l : Lit X C) :
    300 ≤ base code l ∧ base code l ≤ B X C ∧ Whole (base code l) := by
  have h : (1:ℝ) ≤ code l := by exact_mod_cast (show 1 ≤ code l from Numbering.pos l)
  have g : (code l : ℝ) ≤ Fintype.card (Lit X C) := by exact_mod_cast Numbering.bound l
  unfold base B
  exact ⟨by linarith, by linarith,300*(code l : ℤ),by push_cast; rfl⟩

private theorem start_bound (t : Date X C) (i : Person) :
    0 ≤ start F code t i ∧ start F code t i ≤ B X C ∧ Whole (start F code t i) := by
  unfold start
  cases label F t i with
  | none => exact ⟨le_rfl,by unfold B; positivity,0,by norm_num⟩
  | some l =>
    obtain ⟨a,b,c⟩ := base_bound l
    exact ⟨by linarith,b,c⟩

private theorem first_active (t : Date X C) : 300 ≤ start F code t 0 := by
  rcases t with (z|i|⟨i,j⟩)
  · exact (base_bound (z,true)).1
  · exact (base_bound (.inr (i,0),true)).1
  · exact (base_bound (old F i j)).1

private theorem first_bound (t : Date X C) : Expanded.Bound (limit X C) (W F code t) := by
  have b : 0 ≤ B X C := by unfold B; positivity
  obtain ⟨_,i,s⟩ := start_bound F t 0
  obtain ⟨j,l,n⟩ := start_bound F t 1
  obtain ⟨o,p,r⟩ := start_bound F t 2
  obtain ⟨d,e,f⟩ := gap_bound t
  unfold limit W
  exact ⟨by linarith [first_active F t],by linarith,((s.add n).add r).add f⟩

private theorem residual (t : Date X C) (i : Person) :
    3 ≤ (pay F t i : ℝ) - (price t false : ℝ) * start F code t i ∧
    (pay F t i : ℝ) - (price t false : ℝ) * start F code t i ≤ B X C + 150 ∧
    Whole (pay F t i : ℝ) := by
  unfold pay start
  cases label F t i with
  | none =>
    have b : 0 ≤ B X C := by unfold B; positivity
    exact ⟨by norm_num,by norm_num; linarith,3,by norm_num⟩
  | some l =>
    obtain ⟨a,b,c⟩ := base_bound l
    have e : (((300 : ℚ) * code l : ℚ) : ℝ) = base code l := by simp [base]
    simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast] at e ⊢
    rw [e]
    exact ⟨by linarith,by linarith,
      ((pair_price_bound t false).2.2.mul c).add (c.add ⟨150,by norm_num⟩)⟩

private theorem slot_bound (t : Date X C) (i : Person) :
    Expanded.Bound (limit X C) (pay F t i : ℝ) := by
  have b : 0 ≤ B X C := by unfold B; positivity
  obtain ⟨x,y,_⟩ := start_bound F t i
  obtain ⟨p,q',_⟩ := pair_price_bound t false
  obtain ⟨a,c,d⟩ := residual F t i
  unfold limit
  exact ⟨by linarith [mul_nonneg p.le x],by linarith [mul_le_mul q' y x (by norm_num)],d⟩

private theorem pair_second_bound (t : Date X C) :
    Expanded.Bound (limit X C) (second F t : ℝ) := by
  have b : 0 ≤ B X C := by unfold B; positivity
  obtain ⟨i,j,x⟩ := residual F t 0
  obtain ⟨k,l,y⟩ := residual F t 1
  obtain ⟨o,p,z⟩ := residual F t 2
  obtain ⟨a,c,d⟩ := pair_price_bound t false
  obtain ⟨u,v,_⟩ := gap_bound t
  have lo : -2 ≤ (price t false : ℝ) * gap t := by
    linarith [mul_le_mul_of_nonneg_left u a.le]
  have hi : (price t false : ℝ) * gap t ≤ 4 := by
    linarith [mul_le_mul_of_nonneg_left v a.le]
  simp only [limit,second,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,first_eq]
  refine ⟨?_,?_,((x.add y).add z).sub (d.mul (first_bound F t).2.2)⟩ <;>
    unfold W <;> linarith

private theorem bounded_integer {u : ℕ} {z : ℚ} {q : ℝ} (hb : Expanded.Bound q (z:ℝ))
    (le : q ≤ u) : Small u z := by
  obtain ⟨hz,hq,i,hi⟩ := hb
  have hp : (0 : ℝ) < i := hz.trans_eq hi.symm
  have hu : (i : ℝ) ≤ u := hi.trans_le (hq.trans le)
  have pi : 0 < i := by exact_mod_cast hp
  have ui : i ≤ u := by exact_mod_cast hu
  have eq : (i : ℚ) = z := by exact_mod_cast hi
  refine ⟨i.toNat,by omega,by omega,?_⟩
  rw [← eq,← Int.cast_natCast,Int.toNat_of_nonneg pi.le]

variable (E : Type) [Fintype E]

/-- Every entry is a positive integer at most
100(k+3)(7200(x+3c)+500)+4k+14 for x variables, c clauses and k extra consumers. -/
theorem data (t : Date X C) (i : Bool) (h : Person ⊕ E) :
    let u := cap (card X) (card C) (card E)
    Small u (price t i) ∧ Small u (stock F E t i) ∧ Small u (money F E h t) := by
  intro u
  have eq : (u : ℝ) = _ := (Verifier.sizes X C E).2.2
  have a : 0 ≤ scale E * limit X C := by unfold scale limit B; positivity
  have b : 0 ≤ (card E : ℝ) := Nat.cast_nonneg _
  refine ⟨bounded_integer (pair_price_bound t i) (by linarith),?_,?_⟩
  · cases i
    · have hfirst := expanded_bound E t false (first_bound F t)
      apply bounded_integer (q:=scale E * limit X C + (card E : ℝ)*4) _ (by linarith)
      have e : (stock F E t false : ℝ) =
          scale E * (W F code t + ∑ _ : E, smallBundle E t false) := by
        simp only [stock,Bool.false_eq_true,if_false,Finset.sum_const,
          Finset.card_univ,nsmul_eq_mul,mul_add,mul_left_comm (scale E) (card E : ℝ),scalar]
        cases b : cl t <;> norm_num [Labels.qty,Labels.offset,Verifier.factor_eq,first_eq]
      rw [e]
      exact hfirst
    · apply bounded_integer (q:=scale E * limit X C + (card E : ℝ)) _ (by linarith)
      simp only [stock,if_true,Rat.cast_add,Rat.cast_natCast,Rat.cast_mul,Verifier.factor_eq]
      obtain ⟨v,m,z⟩ := pair_second_bound F t
      exact ⟨add_pos_of_pos_of_nonneg (mul_pos (scale_pos E) v) b,
        add_le_add_right (mul_le_mul_of_nonneg_left m (scale_pos E).le) _,
        ((scale_whole E).mul z).add ⟨(card E : ℤ),by simp⟩⟩
  · cases h with
    | inl i =>
      obtain ⟨j,rfl⟩ := (assignment F t).2 i
      apply bounded_integer (q:=scale E * limit X C) _ (by linarith)
      rw [pay_main]
      obtain ⟨p,q,z⟩ := slot_bound F t j
      exact ⟨mul_pos (scale_pos E) p,
        mul_le_mul_of_nonneg_left q (scale_pos E).le,(scale_whole E).mul z⟩
    | inr i => exact ⟨3,by decide,by unfold u cap; omega,by norm_num [money]⟩


open Verifier.Replication (Goods prices supplies incomes)

private theorem unchanged (n : ℕ) {u : ℕ} {z : ℚ} (h : Small u z) : Small ((n+1)*u) z := by
  obtain ⟨i,hi,hu,eq⟩ := h
  exact ⟨i,hi,hu.trans (by rw [Nat.add_mul,one_mul]; omega),eq⟩

private theorem multiplied (n : ℕ) {u : ℕ} {z : ℚ} (h : Small u z) :
    Small ((n+1)*u) (((n : ℚ)+1)*z) := by
  obtain ⟨i,hi,hu,eq⟩ := h
  exact ⟨(n+1)*i,by positivity,Nat.mul_le_mul_left _ hu,by simp [eq]⟩

/-- Replication preserves the restricted price pair. The first supply
and all incomes acquire the same extra factor of n+1. -/
theorem replicated_data (n : ℕ) (t : Date X C) (i : Goods n) (h : Person ⊕ E) :
    let d := (n+1)*cap (card X) (card C) (card E)
    Small d (prices n price t i) ∧ Small d (supplies n (stock F E) t i) ∧
      Small d (incomes n (money F E) h t) := by
  intro d
  have a := data F E t false h
  have b := data F E t true h
  cases i
  · exact ⟨unchanged n a.1,multiplied n a.2.1,multiplied n a.2.2⟩
  · exact ⟨unchanged n b.1,unchanged n b.2.1,multiplied n b.2.2⟩

theorem replicated_widths (n : ℕ) :
    let d := (n+1)*cap (card X) (card C) (card E)
    InputWidth d (prices n (price (X:=X) (C:=C))) ∧
      InputWidth d (supplies n (stock F E)) ∧ InputWidth d (incomes n (money F E)) :=
  ⟨fun t i => (replicated_data F E n t i (.inl 0)).1.width,
   fun t i => (replicated_data F E n t i (.inl 0)).2.1.width,
   fun h t => (replicated_data F E n t none h).2.2.width⟩

omit [Fintype X] [Fintype C] [Numbering X C] in
theorem restricted_price (n : ℕ) (t : Date X C) (i : Goods n) :
    prices n price t i = 1 ∨ prices n price t i = 2 := by
  cases i <;> cases ht : cl t <;> simp [prices,price,ht]

end
end Equilibrium.ThreeAgents.UniformPair
