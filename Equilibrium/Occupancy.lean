import Equilibrium.Reductions

/-! Appendix N.3. We can retain the original two-agent supplies on every
main date. The k agents occupied at the extra dates jointly receive at most
1/B of the own supply. One of the remaining two must then receive strictly
more than the entire supply of any targeting position in that group. -/

namespace Equilibrium.Reductions.N.Large
noncomputable section
open Finset CommonBeliefs Reduction
variable {X C : Type} {k : ℕ}

abbrev People (k : ℕ) := Bool ⊕ Fin k

theorem two_left (f : Fin k → People k) (inj : Function.Injective f) :
    ∃ r : Bool → People k, ∀ (x : People k → ℝ) (e : ℝ), (∀ j, x (f j) ≤ e) →
      (∑ i, x i) ≤ x (r false) + x (r true) + k * e := by
  let A := univ.image f
  have ha : A.card = k := by simp [A,card_image_of_injective _ inj]
  have sub := subset_univ A
  have h : (univ \ A).card = 2 := by
    rw [card_sdiff sub,ha,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
    omega
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp h
  refine ⟨fun i => if i then b else a,fun x e he => ?_⟩
  rw [← sum_sdiff (f := x) sub,eq,sum_pair ne]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ _i ∈ A, e := by
      apply sum_le_sum
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact he j
    _ = _ := by simp [ha]

theorem recover {F : C → Pos → X} {P : Scale X C} (hp : ∀ g, 0 < P g)
    {e : ℝ} (small : ∀ g, (k:ℝ) * e < 1 / P g)
    (x : People k → Node X C → Pos → ℝ)
    (nn : ∀ h t i, 0 ≤ x h t i)
    (clear : ∀ t i, ∑ h, x h t i = supply F P t i)
    (hs : ∀ h, Supported (price F P) (x h))
    (f : Fin k → People k) (inj : Function.Injective f)
    (bound : ∀ t j, x (f j) t .a ≤ e) : Satisfiable F := by
  obtain ⟨r,lim⟩ := two_left f inj
  let c (t : Node X C) := if x (r true) t .a < x (r false) t .a then false else true
  unfold Supported at hs
  choose μ hm rule using hs
  apply (graph_iff F).mp
  refine ⟨c,valid_of_drop c (fun b => μ (r b)) ?_⟩
  intro s t edge
  obtain ⟨j,hj,hg⟩ := target_of_edge edge
  have lo := lim (fun i => x i t .a) e (bound t)
  rw [clear] at lo
  have hi : x (r (c t)) s j ≤ supply F P s j := by
    rw [← clear]
    exact single_le_sum (fun h _ => nn h s j) (mem_univ _)
  simp only [supply,hg,if_neg hj,if_true] at lo hi
  have larger : x (r false) t .a + x (r true) t .a ≤ 2*x (r (c t)) t .a := by
    unfold c
    split <;> linarith
  have size : 2 * (4/P (group F t .a)) + 1/P (group F t .a) < 13/P (group F t .a) := by
    rw [← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right (hp _)]
    norm_num
  have gt : x (r (c t)) s j < x (r (c t)) t .a := by
    linarith only [size,small (group F t .a),larger,hi,lo]
  have less := rule (r (c t)) t .a s j gt
  simp only [price, premium, if_neg hj, if_true, one_mul,hg] at less
  apply fall_of_premium (hp (group F t .a)) (show (0:ℝ) < 0.01 by norm_num) (hm _ _)
  convert less.le using 2
  norm_num


variable [Fintype X] [Fintype C]

def tier : Group X C → ℕ
  | .spare _ => 0
  | .g _ => 1
  | .e _ => 2
  | .u _ _ => 3

def number (g : Group X C) :=
  tier g * Fintype.card (Group X C) + (Fintype.equivFin _ g).val

theorem earlier {g j : Group X C} (h : tier g < tier j) : number g < number j := by
  have he := Nat.mul_le_mul_right (Fintype.card (Group X C)) h
  rw [Nat.succ_mul] at he
  unfold number
  have := (Fintype.equivFin _ g).isLt
  omega

theorem number_inj : Function.Injective (number (X := X) (C := C)) := by
  intro g j eq
  rcases lt_trichotomy (tier g) (tier j) with h | h | h
  · exact (ne_of_lt (earlier h) eq).elim
  · unfold number at eq
    rw [h] at eq
    exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel eq))
  · exact (ne_of_lt (earlier h) eq.symm).elim

def level (X C : Type) [Fintype X] [Fintype C] :=
  (200:ℝ)^(4*Fintype.card (Group X C)+1)

theorem level_large : 1 < level X C := by
  unfold level
  exact one_lt_pow₀ (by norm_num) (by omega)

theorem big (g : Group X C) : 200 * scale number g ≤ level X C := by
  have ht : tier g < 4 := by cases g <;> norm_num [tier]
  have he := Nat.mul_le_mul_right (Fintype.card (Group X C)) ht
  rw [Nat.succ_mul] at he
  unfold scale level
  rw [mul_comm,← pow_succ]
  apply pow_le_pow_right₀ (by norm_num)
  unfold number
  have := (Fintype.equivFin _ g).isLt
  omega

def epsilon (X C : Type) [Fintype X] [Fintype C] (k : ℕ) :=
  1 / (((k:ℝ)+1) * level X C)

theorem epsilon_bounds (k : ℕ) :
    0 < epsilon X C k ∧ epsilon X C k < 1 := by
  have h : 1 < level X C := level_large
  have a : 1 < ((k:ℝ)+1) * level X C := by
    rw [add_mul,one_mul]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (show 0 ≤ level X C by linarith)]
  exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr a⟩

theorem small (k : ℕ) (g : Group X C) : (k : ℝ) * epsilon X C k < 1 / scale number g := by
  have hp : 0 < scale number g := by unfold scale; positivity
  have h := big g
  have hh : 0 < level X C := by linarith
  unfold epsilon
  rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) hp]
  linarith [mul_le_mul_of_nonneg_left (show scale number g ≤ level X C by linarith)
    (Nat.cast_nonneg (α := ℝ) k)]

theorem scale_pos (g : Group X C) : 0 < scale number g := by
  unfold scale
  positivity

theorem gap (F : C → Pos → X) (t : Node X C) :
    ∃ i, 2 * price F (scale number) t i ≤ price F (scale number) t .a ∧
       supply F (scale number) t i ≤ 13 := by
  have source : ∃ i, i ≠ Pos.a ∧ tier (group F t i) < tier (group F t .a) := by
    cases t with
    | anchor x => exact ⟨.c,by decide,by norm_num [group,tier]⟩
    | partner i j => exact ⟨.b,by decide,by norm_num [group,tier]⟩
    | occ i j => exact ⟨.b,by decide,by norm_num [group,tier]⟩
  obtain ⟨i,hi,lt⟩ := source
  have pow : 200 * scale number (group F t i) ≤ scale number (group F t .a) := by
    unfold scale
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (earlier lt)
  have low : 1 ≤ scale number (group F t i) := one_le_pow₀ (by norm_num)
  refine ⟨i, ?_, ?_⟩
  · simp only [price,premium,if_neg hi,if_true]
    linarith
  · simp only [supply,if_neg hi]
    apply (div_le_iff₀ (scale_pos _)).mpr
    linarith

end
end Equilibrium.Reductions.N.Large
