import Equilibrium.ThreeAgentEU

/-!
# Appendix J. Enlarging the three-consumer population

E is an arbitrary finite type indexing the added consumers. The original
three retain their incomes and the household assignment from ThreeAgents.
The additional people have strictly positive incomes. Their demands can
vary freely on their budgets. The reverse implication uses the smallness
of those budgets, never a prescribed allocation.
-/

namespace Equilibrium.ThreeAgents.Expanded
noncomputable section
open scoped Classical
open Equilibrium.CommonBeliefs Equilibrium.Labels
open Finset

variable {X C : Type} (F : Formula X C) (k : Lit X C → ℕ) (E : Type) [Fintype E]

def scale : ℝ := 100 * ((Fintype.card E : ℝ) + 3)
def η : ℝ := 1 / scale E

theorem scale_pos : 0 < scale E := by unfold scale; positivity
theorem tiny_pos : 0 < η E := div_pos one_pos (scale_pos E)

theorem tiny : 4 * η E < 1 := by
  rw [η,← mul_div_assoc,div_lt_iff₀ (scale_pos E)]
  unfold scale
  linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card E)]

theorem aggregate_small : (Fintype.card E : ℝ) * (4 * η E) < 1/10 := by
  rw [η,← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (scale_pos E)]
  unfold scale
  linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card E)]

def smallBundle (t : Date X C) := extra (η E) (cl t)
def smallIncome (t : Date X C) := cost t (smallBundle E t)
def W' (t : Date X C) := W F k t + ∑ _ : E, smallBundle E t false
def V' (t : Date X C) := V F k t + ∑ _ : E, smallBundle E t true

theorem income_formula (t : Date X C) :
    smallIncome E t = if cl t then 14 * η E else 7 * η E := by
  unfold smallIncome cost smallBundle extra
  cases h : cl t <;> norm_num [qty,offset,q,h] <;> ring

theorem income_pos (t : Date X C) : 0 < smallIncome E t := by
  rw [income_formula]
  split <;> exact mul_pos (by norm_num) (tiny_pos E)

theorem bundle_pos (t : Date X C) (g : Bool) : 0 < smallBundle E t g :=
  (extra_bounds (tiny_pos E) (tiny E) (cl t) g).1

/-- The extra consumers cannot collectively purchase even one tenth of
a unit of the first good. -/
theorem limited (t : Date X C) (x : E → Bundle) (nn : ∀ i g, 0 ≤ x i g)
    (budget : ∀ i, cost t (x i) = smallIncome E t) :
    0 ≤ (∑ i, x i false) ∧ (∑ i, x i false) < 1/10 := by
  refine ⟨sum_nonneg (fun i _ => nn i _),?_⟩
  have bound (i : E) : x i false ≤ 4 * η E := by
    have h := budget i
    rw [cost,q,income_formula] at h
    cases hc : cl t <;> simp only [hc, Bool.false_eq_true,if_false,if_true] at h <;>
      linarith only [h,nn i true,tiny_pos E]
  have sum := sum_le_sum (s := (univ : Finset E)) (fun i _ => bound i)
  rw [sum_const,card_univ,nsmul_eq_mul] at sum
  exact sum.trans_lt (aggregate_small E)

/-- U assigns a utility to every permanent consumer, including the extras. -/
def Rational (U : (Person ⊕ E) → Bundle → ℝ) : Prop :=
  (∀ h, ∀ x : Bundle, (∀ g, 0 ≤ x g) → ∀ y : Bundle, (∀ g, x g ≤ y g) →
    x true < y true → U h x < U h y) ∧
  ∃ (x : Date X C → Person → Bundle) (y : Date X C → E → Bundle),
    (∀ t i g, 0 ≤ x t i g) ∧ (∀ t i g, 0 ≤ y t i g) ∧
    (∀ t i, cost t (x t i) = income F k t i) ∧ (∀ t i, cost t (y t i) = smallIncome E t) ∧
    (∀ t, x t 0 false + x t 1 false + x t 2 false + ∑ i, y t i false = W' F k E t) ∧
    (∀ t, x t 0 true + x t 1 true + x t 2 true + ∑ i, y t i true = V' F k E t) ∧
    (∀ t i, ∀ z : Bundle, (∀ g, 0 ≤ z g) → cost t z ≤ income F k t i →
      U (.inl (who F t i)) z ≤ U (.inl (who F t i)) (x t i)) ∧
    ∀ t i, ∀ z : Bundle, (∀ g, 0 ≤ z g) → cost t z ≤ smallIncome E t →
      U (.inr i) z ≤ U (.inr i) (y t i)

/-- Rejecting instances remain impossible even for consumer-specific utilities. -/
theorem recover {U : (Person ⊕ E) → Bundle → ℝ} (h : Rational F k E U) : Satisfiable F := by
  obtain ⟨inc,x,y,nx,ny,bx,by',clear,_,opt,_⟩ := h
  refine extract_approximate F k (U := fun i => U (.inl i))
    ⟨fun i => inc (.inl i),x,nx,bx,?_,opt⟩
  intro t
  obtain ⟨a,b⟩ := limited E t (y t) (ny t) (by' t)
  obtain ⟨c,d⟩ := limited E t (fun _ => smallBundle E t)
    (fun _ g => (bundle_pos E t g).le) (fun _ => rfl)
  have f := clear t
  unfold W' at f
  constructor <;> linarith only [a,b,c,d,f]

def common (u : ℝ → ℝ) (_h : Person ⊕ E) (x : Bundle) := u (x false) + u (x true)

private theorem addTwo (f : Bool → ℝ) : ∑ b, f b = f false + f true := by
  rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
  simp


/-- Use a single index for the original people and all new consumers. -/
theorem realize (v : X → Bool) (pick : C → Person)
    (works : ∀ i, v (F i (pick i)).1 = (F i (pick i)).2)
    (hp : ∀ l, 0 < k l) (inj : Function.Injective k) (L : ℕ) (hl : ∀ l, k l ≤ L) :
    ∃ u, Bernoulli u ∧ Rational F k E (common E u) := by
  obtain ⟨u,hu,⟨inc,x,⟨nn,budget,w,z⟩,opt⟩,hex⟩ :=
    realization_extras F v pick k works hp inj L hl (tiny_pos E) (tiny E)
  refine ⟨u,hu,fun _ => inc 0,x,fun t _ => smallBundle E t,nn,?_,budget,?_,?_,?_,opt,?_⟩
  · exact fun t _ g => (bundle_pos E t g).le
  · exact fun _ _ => rfl
  · intro t; rw [w]; rfl
  · intro t; rw [z]; rfl
  · intro t i y hy hc
    have cb (b : Bundle) : (∑ g, price (cl t) g * b g) = cost t b := by
      rw [addTwo]
      simp [cost,price,q]
    have he := hex (cl t) y hy (by rw [cb,cb]; exact hc)
    rw [addTwo,addTwo] at he
    simpa [common,smallBundle] using he

variable [Fintype X] [Fintype C]

/-- Every finite number of added consumers is permitted, including zero. -/
theorem signed_to_common :
    Satisfiable F ↔ ∃ u, Bernoulli u ∧ Rational F code E (common E u) := by
  constructor
  · rintro ⟨v,hv⟩
    choose j hj using hv
    refine realize F code E v j hj (fun _ => Nat.succ_pos _) ?_ _ code_bound
    intro x y he
    exact (Fintype.equivFin _).injective (Fin.ext (Nat.succ.inj he))
  · rintro ⟨_,_,h⟩
    exact recover F code E h

theorem signed_to_general :
    Satisfiable F ↔ ∃ U, Rational F code E U := by
  constructor
  · intro h
    obtain ⟨u,_,hu⟩ := (signed_to_common F E).mp h
    exact ⟨common E u,hu⟩
  · rintro ⟨U,h⟩
    exact recover F code E h


/-! ## Positivity, integrality, and polynomial numerical bounds -/

def Whole (x : ℝ) := ∃ i : ℤ, (i : ℝ) = x

lemma Whole.add {x y : ℝ} (a : Whole x) (b : Whole y) : Whole (x+y) := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨i+j,Int.cast_add _ _⟩

lemma Whole.mul {x y : ℝ} (a : Whole x) (b : Whole y) : Whole (x*y) := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨i*j,Int.cast_mul _ _⟩

lemma Whole.sub {x y : ℝ} (a : Whole x) (b : Whole y) : Whole (x-y) := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨i-j,Int.cast_sub _ _⟩

def Bound (B x : ℝ) : Prop := 0 < x ∧ x ≤ B ∧ Whole x

omit [Fintype X] [Fintype C] in
lemma q_bound (t : Date X C) : Bound 10 (q t) := by
  unfold q
  split
  · exact ⟨by norm_num,le_refl _,10,by norm_num⟩
  · exact ⟨by norm_num,by norm_num,2,by norm_num⟩

omit [Fintype X] [Fintype C] in
lemma gap_bound (t : Date X C) : -1 ≤ gap t ∧ gap t ≤ 2 ∧ Whole (gap t) := by
  rcases t with (_|_|_)
  · exact ⟨le_rfl,by norm_num [gap],-1,by norm_num [gap]⟩
  · exact ⟨by norm_num [gap],by norm_num [gap],1,by norm_num [gap]⟩
  · exact ⟨by norm_num [gap],le_rfl,2,by norm_num [gap]⟩

def B (X C : Type) [Fintype X] [Fintype C] : ℝ := 300 * (Fintype.card (Lit X C) : ℝ)
def limit (X C : Type) [Fintype X] [Fintype C] : ℝ := 12 * B X C + 500

theorem base_bound (l : Lit X C) :
    300 ≤ base code l ∧ base code l ≤ B X C ∧ Whole (base code l) := by
  have h : (1:ℝ) ≤ code l := by exact_mod_cast (show 1 ≤ code l from Nat.succ_pos _)
  have g : (code l : ℝ) ≤ Fintype.card (Lit X C) := by exact_mod_cast code_bound l
  unfold base B
  exact ⟨by linarith, by linarith,300*(code l : ℤ),by push_cast; rfl⟩

theorem start_bound (t : Date X C) (i : Person) :
    0 ≤ start F code t i ∧ start F code t i ≤ B X C ∧ Whole (start F code t i) := by
  unfold start
  cases label F t i with
  | none => exact ⟨le_rfl,by unfold B; positivity,0,by norm_num⟩
  | some l =>
    obtain ⟨a,b,c⟩ := base_bound l
    exact ⟨by linarith,b,c⟩

theorem first_active (t : Date X C) : 300 ≤ start F code t 0 := by
  rcases t with (z|i|⟨i,j⟩)
  · exact (base_bound (z,true)).1
  · exact (base_bound (.inr (i,0),true)).1
  · exact (base_bound (old F i j)).1

theorem excess_bound (t : Date X C) (i : Person) :
    7 ≤ income F code t i - q t * start F code t i ∧
    income F code t i - q t * start F code t i ≤ B X C + 150 ∧ Whole (income F code t i) := by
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

theorem first_bound (t : Date X C) : Bound (limit X C) (W F code t) := by
  have b : 0 ≤ B X C := by unfold B; positivity
  obtain ⟨_,i,s⟩ := start_bound F t 0
  obtain ⟨j,l,n⟩ := start_bound F t 1
  obtain ⟨o,p,r⟩ := start_bound F t 2
  obtain ⟨d,e,f⟩ := gap_bound t
  unfold limit W
  exact ⟨by linarith [first_active F t],by linarith,((s.add n).add r).add f⟩

theorem orig_income_bound (t : Date X C) (i : Person) :
    Bound (limit X C) (income F code t i) := by
  have b : 0 ≤ B X C := by unfold B; positivity
  obtain ⟨x,y,_⟩ := start_bound F t i
  obtain ⟨p,q',_⟩ := q_bound t
  obtain ⟨a,c,d⟩ := excess_bound F t i
  unfold limit
  exact ⟨by linarith [mul_nonneg p.le x],by linarith [mul_le_mul q' y x (by norm_num)],d⟩

theorem second_bound (t : Date X C) : Bound (limit X C) (V F code t) := by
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


theorem scale_whole : Whole (scale E) := by
  refine ⟨100 * ((Fintype.card E : ℤ) + 3),?_⟩
  unfold scale
  push_cast
  rfl

omit [Fintype X] [Fintype C] in
theorem scalar (t : Date X C) (g : Bool) :
    scale E * smallBundle E t g = qty 0 .inactive (cl t) g := by
  rw [smallBundle,extra,← mul_assoc,η,mul_div_cancel₀ _ (scale_pos E).ne',one_mul]

omit [Fintype X] [Fintype C] in
theorem summand (t : Date X C) (g : Bool) :
    Bound 4 (scale E * smallBundle E t g) := by
  rw [scalar]
  cases cl t <;> cases g
  · exact ⟨by norm_num [qty,offset],by norm_num [qty,offset],2,by norm_num [qty,offset]⟩
  · exact ⟨by norm_num [qty,offset],by norm_num [qty,offset],3,by norm_num [qty,offset]⟩
  · exact ⟨by norm_num [qty,offset],by norm_num [qty,offset],1,by norm_num [qty,offset]⟩
  · exact ⟨by norm_num [qty,offset],by norm_num [qty,offset],4,by norm_num [qty,offset]⟩

theorem expanded_bound (t : Date X C) (g : Bool) {x : ℝ} (h : Bound (limit X C) x) :
    Bound (scale E * limit X C + (Fintype.card E : ℝ) * 4)
      (scale E * (x + ∑ _ : E, smallBundle E t g)) := by
  obtain ⟨a,b,c⟩ := summand E t g
  have n : 0 ≤ (Fintype.card E : ℝ) := Nat.cast_nonneg _
  rw [sum_const,card_univ,nsmul_eq_mul,mul_add,mul_left_comm (scale E) (Fintype.card E : ℝ)]
  exact ⟨add_pos_of_pos_of_nonneg (mul_pos (scale_pos E) h.1) (mul_nonneg n a.le),
    add_le_add (mul_le_mul_of_nonneg_left h.2.1 (scale_pos E).le) (mul_le_mul_of_nonneg_left b n),
    ((scale_whole E).mul h.2.2).add (Whole.mul ⟨(Fintype.card E : ℤ),by simp⟩ c)⟩

omit [Fintype X] [Fintype C] in
theorem small_scaled (t : Date X C) :
    scale E * smallIncome E t = if cl t then 14 else 7 := by
  have e : scale E * η E = 1 := mul_div_cancel₀ _ (scale_pos E).ne'
  rw [income_formula]
  split <;> linarith only [e]

/-- Every input value after the prescribed scale is a positive integer.
The bounds are polynomial in the number of literal labels and consumers. -/
theorem integer_data (t : Date X C) (i : Person) :
    Bound 10 (q t) ∧
    Bound (scale E * limit X C) (scale E * income F code t i) ∧
    Bound 14 (scale E * smallIncome E t) ∧
    Bound (scale E * limit X C + (Fintype.card E : ℝ) * 4) (scale E * W' F code E t) ∧
    Bound (scale E * limit X C + (Fintype.card E : ℝ) * 4) (scale E * V' F code E t) := by
  have h := orig_income_bound F t i
  refine ⟨q_bound t,⟨mul_pos (scale_pos E) h.1,
      mul_le_mul_of_nonneg_left h.2.1 (scale_pos E).le,(scale_whole E).mul h.2.2⟩,
    ?_,expanded_bound E t false (first_bound F t),expanded_bound E t true (second_bound F t)⟩
  rw [small_scaled]
  split
  · exact ⟨by norm_num,le_rfl,14,by norm_num⟩
  · exact ⟨by norm_num,by norm_num,7,by norm_num⟩


/-! ## Exact rescaling of the original maximization problem -/

def AtScale (s : ℝ) (U : (Person ⊕ E) → Bundle → ℝ) : Prop :=
  (∀ h, ∀ x : Bundle, (∀ g, 0 ≤ x g) → ∀ y : Bundle, (∀ g, x g ≤ y g) →
    x true < y true → U h x < U h y) ∧
  ∃ (x : Date X C → Person → Bundle) (y : Date X C → E → Bundle),
    (∀ t i g, 0 ≤ x t i g) ∧ (∀ t i g, 0 ≤ y t i g) ∧
    (∀ t i, cost t (x t i) = s * income F k t i) ∧ (∀ t i, cost t (y t i) = s * smallIncome E t) ∧
    (∀ t, x t 0 false + x t 1 false + x t 2 false + ∑ i, y t i false = s * W' F k E t) ∧
    (∀ t, x t 0 true + x t 1 true + x t 2 true + ∑ i, y t i true = s * V' F k E t) ∧
    (∀ t i, ∀ z : Bundle, (∀ g, 0 ≤ z g) → cost t z ≤ s * income F k t i →
      U (.inl (who F t i)) z ≤ U (.inl (who F t i)) (x t i)) ∧
    ∀ t i, ∀ z : Bundle, (∀ g, 0 ≤ z g) → cost t z ≤ s * smallIncome E t →
      U (.inr i) z ≤ U (.inr i) (y t i)

omit [Fintype X] [Fintype C] in
lemma at_one (U : (Person ⊕ E) → Bundle → ℝ) :
    AtScale F k E 1 U ↔ Rational F k E U := by simp only [AtScale,Rational,one_mul]

def times (ρ : ℝ) (x : Bundle) : Bundle := fun g => ρ * x g
def divide (ρ : ℝ) (x : Bundle) : Bundle := fun g => x g / ρ

lemma divide_times {ρ : ℝ} (h : 0 < ρ) (x : Bundle) : divide ρ (times ρ x) = x := by
  funext g
  exact mul_div_cancel_left₀ _ h.ne'

omit [Fintype X] [Fintype C] in
lemma cost_times (t : Date X C) (ρ : ℝ) (x : Bundle) :
    cost t (times ρ x) = ρ * cost t x := by unfold cost times; ring

omit [Fintype X] [Fintype C] in
lemma cost_divide (t : Date X C) (ρ : ℝ) (x : Bundle) :
    cost t (divide ρ x) = cost t x / ρ := by
  unfold cost divide
  rw [← mul_div_assoc,← add_div]

omit [Fintype X] [Fintype C] in
theorem change_units {U : (Person ⊕ E) → Bundle → ℝ} {a b ρ : ℝ} (hr : 0 < ρ)
    (eq : ρ * a = b) (h : AtScale F k E a U) :
    AtScale F k E b (fun i z => U i (divide ρ z)) := by
  obtain ⟨inc,x,y,nx,ny,bx,by',w,v,ox,oy⟩ := h
  subst b
  refine ⟨?_,fun t i => times ρ (x t i),fun t i => times ρ (y t i),
    fun t i g => mul_nonneg hr.le (nx t i g),fun t i g => mul_nonneg hr.le (ny t i g),
    ?_,?_,?_,?_,?_,?_⟩
  · intro i z nz u hzu hlt
    exact inc i (divide ρ z) (fun g => div_nonneg (nz g) hr.le) (divide ρ u)
      (fun g => div_le_div_of_nonneg_right (hzu g) hr.le) (div_lt_div_of_pos_right hlt hr)
  · intro t i; rw [cost_times,bx,mul_assoc]
  · intro t i; rw [cost_times,by',mul_assoc]
  · intro t
    unfold times
    rw [← mul_sum,← mul_add,← mul_add,← mul_add,w,mul_assoc]
  · intro t
    unfold times
    rw [← mul_sum,← mul_add,← mul_add,← mul_add,v,mul_assoc]
  · intro t i z nz hz
    simp only [divide_times hr]
    apply ox t i (divide ρ z) (fun g => div_nonneg (nz g) hr.le)
    rw [cost_divide,div_le_iff₀ hr]
    linarith only [hz]
  · intro t i z nz hz
    simp only [divide_times hr]
    apply oy t i (divide ρ z) (fun g => div_nonneg (nz g) hr.le)
    rw [cost_divide,div_le_iff₀ hr]
    linarith only [hz]

theorem rescale_index {u : ℝ → ℝ} {ρ : ℝ} (hu : Bernoulli u) (hr : 0 < ρ) :
    Bernoulli (fun x => u (x/ρ)) := by
  have nonneg {x : ℝ} (h : x ∈ Set.Ici (0:ℝ)) : x/ρ ∈ Set.Ici (0:ℝ) :=
    div_nonneg h hr.le
  refine ⟨?_,?_,convex_Ici _,?_⟩
  · exact hu.1.comp (continuousOn_id.div_const ρ) (fun _ hx => nonneg hx)
  · exact fun _ hx _ hy h => hu.2.1 (nonneg hx) (nonneg hy) (div_lt_div_of_pos_right h hr)
  · intro x hx y hy hxy a b ha hb hab
    have ne : x/ρ ≠ y/ρ := by
      intro h
      exact hxy ((div_left_inj' hr.ne').mp h)
    have h := hu.2.2.2 (nonneg hx) (nonneg hy) ne ha hb hab
    simp only [smul_eq_mul] at h ⊢
    rw [add_div,mul_div_assoc,mul_div_assoc]
    exact h


/-- The expanded integer instance implies satisfiability even under the weak
monotonicity requirement used in the extraction. -/
theorem integer_recover {U : (Person ⊕ E) → Bundle → ℝ}
    (h : AtScale F code E (scale E) U) : Satisfiable F := by
  have hh := change_units F code E (tiny_pos E)
    (div_mul_cancel₀ 1 (scale_pos E).ne') h
  exact recover F code E ((at_one F code E _).mp hh)

/-- The scaled positive-integer instance admits one common index, with
optimality and exact clearing, for any finite type of extra consumers. -/
theorem integer_common :
    Satisfiable F ↔ ∃ u, Bernoulli u ∧ AtScale F code E (scale E) (common E u) := by
  constructor
  · intro h
    obtain ⟨u,hu,ok⟩ := (signed_to_common F E).mp h
    have hh := change_units F code E (scale_pos E) (mul_one _) ((at_one F code E _).mpr ok)
    exact ⟨fun z => u (z / scale E),rescale_index hu (scale_pos E),hh⟩
  · rintro ⟨_,_,h⟩
    exact integer_recover F E h

theorem integer_general :
    Satisfiable F ↔ ∃ U, AtScale F code E (scale E) U := by
  constructor
  · intro h
    obtain ⟨u,_,ok⟩ := (integer_common F E).mp h
    exact ⟨_,ok⟩
  · rintro ⟨U,h⟩
    exact integer_recover F E h

end
end Equilibrium.ThreeAgents.Expanded

