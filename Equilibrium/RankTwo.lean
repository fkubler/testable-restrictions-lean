import Equilibrium.Projection
import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Rank at most two and price normalization

Use the row rank of the unnormalized price matrix. Divide each budget
by a strictly positive numeraire price. Two distinct normalized rows
determine a line containing all normalized rows. If none are distinct,
a constant parametrization suffices.
-/

noncomputable section
namespace Equilibrium.Projection
variable {T G : Type*}

/-- Matrix row rank, defined as the largest size of a linearly independent
family of rows. The rank set is bounded above by the number of dates. -/
def rowRank (P : Matrix T G ℝ) : ℕ :=
  sSup {n | ∃ f : Fin n → T, LinearIndependent ℝ (P.row ∘ f)}

private theorem row_card_le [Fintype T] {P : Matrix T G ℝ}
    {n : ℕ} (f : Fin n → T) (h : LinearIndependent ℝ (P.row ∘ f)) : n ≤ rowRank P := by
  refine le_csSup ⟨Fintype.card T,?_⟩ ⟨f,h⟩
  rintro k ⟨g,hg⟩
  have inj : Function.Injective g := fun i j he => hg.injective (congrArg P.row he)
  simpa using Fintype.card_le_of_injective g inj

variable (p : T → G → ℝ) (g₀ : G)

def normal (i : T) (g : G) : ℝ := p i g / p i g₀

private theorem dependent [Fintype T] (hp : ∀ i, 0 < p i g₀)
    (hr : rowRank (Matrix.of p) ≤ 2) (s t u : T) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ a + b + c = 0 ∧
      ∀ g, a * normal p g₀ s g + b * normal p g₀ t g + c * normal p g₀ u g = 0 := by
  let f : Fin 3 → T := ![s,t,u]
  have dep : ¬ LinearIndependent ℝ ((Matrix.of p).row ∘ f) := by
    intro hi
    have := (row_card_le f hi).trans hr
    omega
  obtain ⟨x,hx,j,hj⟩ := Fintype.not_linearIndependent_iff.mp dep
  have eq (g : G) : x 0 * p s g + x 1 * p t g + x 2 * p u g = 0 := by
    have e := congrFun hx g
    simp [Fin.sum_univ_succ, f, Matrix.row] at e
    simpa [add_assoc] using e
  refine ⟨x 0 * p s g₀,x 1 * p t g₀,x 2 * p u g₀,?_,eq g₀,?_⟩
  · have hs := (hp s).ne'
    have ht := (hp t).ne'
    have hu := (hp u).ne'
    fin_cases j
    · exact .inl (mul_ne_zero hj hs)
    · exact .inr (.inl (mul_ne_zero hj ht))
    · exact .inr (.inr (mul_ne_zero hj hu))
  · intro g
    have cancel (t : T) (y : ℝ) : y * p t g₀ * normal p g₀ t g = y * p t g := by
      unfold normal
      rw [mul_assoc,mul_div_cancel₀ _ (hp t).ne']
    rw [cancel,cancel,cancel,eq]

/-- The normalized price rows are collinear. No hypothesis that the
rows are distinct, or that the rank is exactly two, is needed. -/
theorem normalized_line [Fintype T] (hp : ∀ i, 0 < p i g₀)
    (hr : rowRank (Matrix.of p) ≤ 2) :
    ∃ (base v : G → ℝ) (q : T → ℝ), base g₀ = 1 ∧ v g₀ = 0 ∧
      ∀ t g, normal p g₀ t g = base g + q t * v g := by
  classical
  have one (t : T) : normal p g₀ t g₀ = 1 := div_self (hp t).ne'
  rcases isEmpty_or_nonempty T with ht|ht
  · exact ⟨fun _ => 1,0,0,rfl,rfl,fun t => isEmptyElim t⟩
  obtain ⟨s⟩ := ht
  by_cases e : ∀ t, normal p g₀ s = normal p g₀ t
  · refine ⟨normal p g₀ s,0,0,one s,rfl,fun t g => ?_⟩
    simp [← e t]
  push_neg at e
  obtain ⟨t,ne⟩ := e
  have affine (u : T) : ∃ q : ℝ, ∀ g, normal p g₀ u g =
      normal p g₀ s g + q * (normal p g₀ t g - normal p g₀ s g) := by
    obtain ⟨a,b,c,nz,sum,eq⟩ := dependent p g₀ hp hr s t u
    have hc : c ≠ 0 := by
      intro ec
      subst c
      have hb : b = 0 := by
        by_contra hb
        apply ne
        funext g
        apply mul_left_cancel₀ hb
        linear_combination normal p g₀ s g * sum - eq g
      have ha : a = 0 := by linarith
      simp [ha,hb] at nz
    refine ⟨-b/c,fun g => ?_⟩
    rw [← sub_eq_iff_eq_add',div_mul_eq_mul_div,eq_div_iff hc]
    linear_combination eq g - normal p g₀ s g * sum
  choose q hq using affine
  exact ⟨normal p g₀ s,normal p g₀ t - normal p g₀ s,q,one s,
    by simp [one],hq⟩

private theorem coefficients (a b c : ℝ) :
    ∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x+y+z = 0 ∧ x*a+y*b+z*c = 0 := by
  by_cases e : a = b
  · exact ⟨1,-1,0, .inl one_ne_zero, by ring, by rw [e]; ring⟩
  · exact ⟨b-c,c-a,a-b,.inr (.inr (sub_ne_zero.mpr e)),by ring,by ring⟩

private theorem dependent_of_line (hp : ∀ i, 0 < p i g₀)
    {base v : G → ℝ} {q : T → ℝ}
    (line : ∀ t g, normal p g₀ t g = base g + q t * v g) (f : Fin 3 → T) :
    ¬ LinearIndependent ℝ ((Matrix.of p).row ∘ f) := by
  obtain ⟨x,y,z,nz,hs,hq⟩ := coefficients (q (f 0)) (q (f 1)) (q (f 2))
  refine Fintype.not_linearIndependent_iff.mpr
    ⟨![x/p (f 0) g₀,y/p (f 1) g₀,z/p (f 2) g₀],?_,?_⟩
  · funext g
    have e (i : T) (a : ℝ) :
        a / p i g₀ * p i g = a * (base g + q i * v g) := by
      rw [← line,normal,div_mul_eq_mul_div,mul_div_assoc]
    simp [Fin.sum_univ_succ, Matrix.row, e]
    linear_combination base g * hs + v g * hq
  · rcases nz with h|h|h
    · exact ⟨0,div_ne_zero h (hp (f 0)).ne'⟩
    · exact ⟨1,div_ne_zero h (hp (f 1)).ne'⟩
    · exact ⟨2,div_ne_zero h (hp (f 2)).ne'⟩

/-- With a common positive numeraire, collinearity of the normalized rows
characterizes the rank bound on the unnormalized matrix. -/
theorem rank_iff_normalized_line [Fintype T] (hp : ∀ i, 0 < p i g₀) :
    rowRank (Matrix.of p) ≤ 2 ↔
      ∃ (base v : G → ℝ) (q : T → ℝ), base g₀ = 1 ∧ v g₀ = 0 ∧
        ∀ t g, normal p g₀ t g = base g + q t * v g := by
  refine ⟨normalized_line p g₀ hp, ?_⟩
  rintro ⟨base,v,q,_,_,line⟩
  refine csSup_le ⟨0,Fin.elim0,linearIndependent_empty_type⟩ ?_
  rintro n ⟨f,hi⟩
  by_contra hn
  have b : 3 ≤ n := by omega
  exact dependent_of_line p g₀ hp line (f ∘ Fin.castLE b)
    (hi.comp _ (Fin.castLE_injective b))

variable [Fintype G]

theorem normal_dot (t : T) (x : G → ℝ) :
    dot (normal p g₀ t) x = dot (p t) x / p t g₀ := by
  change (∑ g, p t g / p t g₀ * x g) = (∑ g, p t g * x g) / p t g₀
  simp only [Finset.sum_div,div_mul_eq_mul_div]

theorem normal_box (hp : ∀ i, 0 < p i g₀) (t : T) (w : G → ℝ) (m : ℝ) :
    box (normal p g₀ t) w (m / p t g₀) = box (p t) w m := by
  ext x
  simp only [box,Set.mem_inter_iff,Set.mem_setOf_eq,normal_dot,div_left_inj' (hp t).ne']

theorem normal_garp (hp : ∀ i, 0 < p i g₀) (x : T → G → ℝ) :
    GARP (fun i j => dot (normal p g₀ i) (x j)) ↔
    GARP (fun i j => dot (p i) (x j)) := by
  simp only [GARP,Path,normal_dot,div_le_div_iff_of_pos_right (hp _)]

/-- Proposition 1 starting with raw prices and incomes. The test uses
normalized incomes. Both the attainable intervals and the revealed
preference condition on the right refer to the original budgets. -/
theorem proposition1_of_rank [Fintype T] (w : T → G → ℝ) (A B : T → ℝ)
    (hp : ∀ i, 0 < p i g₀) (hr : rowRank (Matrix.of p) ≤ 2)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (bal : ∀ i, A i + B i = dot (p i) (w i)) :
    ∃ (base v : G → ℝ) (q lo hi : T → ℝ),
      (∀ i g, p i g / p i g₀ = base g + q i * v g) ∧
      (∀ t, lo t ≤ hi t) ∧
      (∀ t z, (lo t ≤ z ∧ z ≤ hi t) ↔
        ∃ x ∈ box (p t) (w t) (A t), dot v x = z) ∧
      ((Lines.mk q (fun i => A i / p i g₀) (fun i => B i / p i g₀)
        (fun i => dot v (w i)) lo hi).graph.accepts ↔
        ∃ x : T → G → ℝ, (∀ t, x t ∈ box (p t) (w t) (A t)) ∧
          GARP (fun i j => dot (p i) (x j)) ∧
          GARP (fun i j => dot (p i) (w j - x j))) := by
  obtain ⟨base,v,q,_,_,line⟩ := normalized_line p g₀ hp hr
  let D : Data T G :=
    ⟨normal p g₀,w,fun i => A i / p i g₀,fun i => B i / p i g₀,base,v,q,line,hw,
      fun i => div_nonneg (ha i) (hp i).le,fun i => div_nonneg (hb i) (hp i).le,
      fun i => by rw [normal_dot,← bal,add_div]⟩
  obtain ⟨lo,hi,ok,intervals,test⟩ := D.proposition1
  refine ⟨base,v,q,lo,hi,line,ok,?_,test.trans ?_⟩
  · simpa only [D,normal_box p g₀ hp] using intervals
  · unfold Data.revealed
    apply exists_congr
    intro x
    simp only [D,normal_box p g₀ hp,normal_garp p g₀ hp x,
      normal_garp p g₀ hp (fun j => w j - x j)]

end Equilibrium.Projection
