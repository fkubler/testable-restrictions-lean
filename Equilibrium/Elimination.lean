import Equilibrium.WeightGraph
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Eliminating multipliers and probability coordinates (Appendix O.2)

The results below are mathematical equivalences over real numbers. In
particular, the Fourier–Motzkin step covers strict bounds of either sign,
absent lower or upper bounds, and zero coefficients.
-/

namespace Equilibrium.Elimination

noncomputable section

open Equilibrium.WeightGraph
open Equilibrium.CommonBeliefs
open Finset
open Real (exp log)
variable {V A S : Type*}

/-- Nonempty directed walk on the multigraph of labelled edges. -/
inductive AddWalk (valid : V → V → A → Prop) (w : V → V → A → ℝ) :
    V → V → ℝ → Prop
  | edge (i j : V) (a : A) (h : valid i j a) : AddWalk valid w i j (w i j a)
  | join {i j k : V} {x y : ℝ} : AddWalk valid w i j x → AddWalk valid w j k y →
      AddWalk valid w i k (x+y)

private theorem unpack [Fintype A] {valid : V → V → A → Prop} {w : V → V → A → ℝ}
    {i j : V} {c : ℝ}
    (h : Walk (largest valid (fun i j a => exp (w i j a))) i j c) :
    c = 0 ∨ ∃ x, AddWalk valid w i j x ∧ c = exp x := by
  induction h with
  | edge i j =>
    rcases attained valid (fun i j a => exp (w i j a)) i j with he|⟨a,ha,he⟩
    · exact Or.inl he
    · exact Or.inr ⟨_,.edge i j a ha,he.symm⟩
  | join _ _ hx hy =>
    rcases hx with rfl|⟨x,xx,rfl⟩
    · exact Or.inl (zero_mul _)
    rcases hy with rfl|⟨y,yy,rfl⟩
    · exact Or.inl (mul_zero _)
    exact Or.inr ⟨_,.join xx yy,(Real.exp_add x y).symm⟩

private theorem telescopes {valid : V → V → A → Prop} {w : V → V → A → ℝ}
    {z : V → ℝ} (hz : ∀ i j a, valid i j a → w i j a < z j - z i)
    {i j : V} {c : ℝ} (h : AddWalk valid w i j c) : c < z j - z i := by
  induction h with
  | edge i j a e => exact hz i j a e
  | join _ _ x y => linarith

/-- Claim O.3. All strictly negative closed walks are equivalent to strict
difference constraints, including loops and parallel edges. -/
theorem claimO3 [Fintype V] [Fintype A] (valid : V → V → A → Prop) (w : V → V → A → ℝ) :
    (∃ z : V → ℝ, ∀ i j a, valid i j a → w i j a < z j - z i) ↔
      ∀ i c, AddWalk valid w i i c → c < 0 := by
  constructor
  · rintro ⟨z,hz⟩ i c h
    simpa using telescopes hz h
  · intro hn
    have hc : Cycles true (largest valid (fun i j a => exp (w i j a))) := by
      intro i c h
      rw [bound_strict]
      rcases unpack h with rfl|⟨x,hx,rfl⟩
      · exact zero_lt_one
      · exact Real.exp_lt_one_iff.mpr (hn i x hx)
    obtain ⟨μ,hp,hm⟩ := (compress _ _).mp hc
    refine ⟨fun i => log (μ i), fun i j a ha => ?_⟩
    have hh := Real.log_lt_log (mul_pos (hp i) (Real.exp_pos (w i j a)))
      ((hm i j a ha).2 rfl)
    rw [Real.log_mul (hp i).ne' (Real.exp_pos _).ne',Real.log_exp] at hh
    dsimp only
    linarith

/-- The arrow weight in (19). -/
def logWeight (p : V → S → ℝ) (b : S → ℝ) (t r : V) (a : S × S) : ℝ :=
  log (p t a.1 / p r a.2) + b a.2 - b a.1

/-- Normalizing the exponential of a feasible vector recovers probabilities. -/
private theorem normalize [Fintype S] [Nonempty S] (b : S → ℝ) :
    ∃ π : S → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i) = 1 ∧
      ∀ i j, log (π i) - log (π j) = b i - b j := by
  let C := ∑ i, exp (b i)
  have hc : 0 < C := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  refine ⟨fun i => exp (b i) / C,fun i => div_pos (Real.exp_pos _) hc,?_,?_⟩
  · rw [← sum_div]
    exact div_self hc.ne'
  · intro i j
    simp only [Real.log_div (Real.exp_pos _).ne' hc.ne',Real.log_exp]
    ring

private theorem log_pair {m n p q a b : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (hb : 0 < b) :
    m * (p / a) < n * (q / b) ↔
      log (p / q) + log b - log a < log n - log m := by
  rw [← Real.log_lt_log_iff (mul_pos hm (div_pos hp ha)) (mul_pos hn (div_pos hq hb)),
    Real.log_mul hm.ne' (div_pos hp ha).ne',Real.log_mul hn.ne' (div_pos hq hb).ne',
    Real.log_div hp.ne' ha.ne',Real.log_div hq.ne' hb.ne',Real.log_div hp.ne' hq.ne']
  constructor <;> intro h <;> linarith

/-- For observed choices of a whole population the same unknown probabilities
must pass every consumer's closed-walk conditions. The utility indices and
multipliers remain consumer specific. -/
theorem eliminate_multipliers [Fintype V] [Fintype S] [Nonempty S] {H : Type*}
    {p : V → S → ℝ} (hp : ∀ t i, 0 < p t i)
    {x : H → V → S → ℝ} (hx : ∀ h t i, 0 ≤ x h t i) :
    (∃ π : S → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i) = 1 ∧
      ∀ h, ∃ f : ℝ → ℝ, Bernoulli f ∧ ∀ t, Optimal (p t) π (x h t) (fun _ => f)) ↔
    ∃ b : S → ℝ, ∀ h t c,
      AddWalk (fun t r (a : S × S) => x h r a.2 < x h t a.1)
        (logWeight p b) t t c → c < 0 := by
  constructor
  · rintro ⟨π,hπ,_,hu⟩
    refine ⟨fun i => log (π i), fun h => ?_⟩
    obtain ⟨μ,hμ,hm⟩ := (lemma1_eu hp (fun _ => hπ) (hx h)).mpr (hu h)
    apply (claimO3 _ _).mp
    exact ⟨fun t => log (μ t), fun t r a ha =>
      (log_pair (hμ t) (hμ r) (hp t a.1) (hp r a.2) (hπ a.1) (hπ a.2)).mp
        (hm t a.1 r a.2 ha)⟩
  · rintro ⟨b,hb⟩
    obtain ⟨π,hπ,h1,hn⟩ := normalize b
    refine ⟨π,hπ,h1,fun h => (lemma1_eu hp (fun _ => hπ) (hx h)).mp ?_⟩
    obtain ⟨z,hz⟩ := (claimO3 _ _).mpr (hb h)
    refine ⟨fun t => exp (z t),fun _ => Real.exp_pos _, ?_⟩
    intro t i r j hlt
    apply (log_pair (Real.exp_pos _) (Real.exp_pos _) (hp t i) (hp r j) (hπ i) (hπ j)).mpr
    rw [Real.log_exp,Real.log_exp]
    have h' := hz t r (i,j) hlt
    simp only [logWeight] at h'
    linarith [hn j i]


/-! ## Strict Fourier–Motzkin elimination -/

private theorem separates (L U : Finset ℝ) (h : ∀ l ∈ L, ∀ u ∈ U, l < u) :
    ∃ c : ℝ, (∀ l ∈ L, l < c) ∧ (∀ u ∈ U, c < u) := by
  by_cases hl : L.Nonempty
  · let l := L.max' hl
    have ll (x) (hx : x ∈ L) : x ≤ l := le_max' L x hx
    by_cases hu : U.Nonempty
    · let u := U.min' hu
      have uu (y) (hy : y ∈ U) : u ≤ y := min'_le U y hy
      obtain ⟨c,a,b⟩ := exists_between (h l (max'_mem L hl) u (min'_mem U hu))
      exact ⟨c,fun x hx => (ll x hx).trans_lt a,fun y hy => b.trans_le (uu y hy)⟩
    · exact ⟨l+1,fun x hx => (ll x hx).trans_lt (lt_add_one _),
        fun u hu' => (hu ⟨u,hu'⟩).elim⟩
  · by_cases hu : U.Nonempty
    · exact ⟨U.min' hu - 1, fun l h' => (hl ⟨l,h'⟩).elim,
        fun u hu' => lt_of_lt_of_le (sub_lt_self _ zero_lt_one) (min'_le U u hu')⟩
    · exact ⟨0,fun l h' => (hl ⟨l,h'⟩).elim,fun u h' => (hu ⟨u,h'⟩).elim⟩

/-- Eliminate a coordinate x from any finite system. The right side is the
residual after the other coordinates have been fixed arbitrarily. Zero
coefficients must be retained. No closed-inequality relaxation is used. -/
theorem fourier_motzkin [Fintype A] (a rhs : A → ℝ) :
    (∃ x : ℝ, ∀ i, a i * x < rhs i) ↔
      (∀ i, a i = 0 → 0 < rhs i) ∧
      ∀ i j, a i < 0 → 0 < a j → 0 < a j * rhs i + (-a i) * rhs j := by
  classical
  constructor
  · rintro ⟨x,h⟩
    constructor
    · intro i hi
      simpa [hi] using h i
    · intro i j hi hj
      linarith [mul_lt_mul_of_pos_left (h i) hj, mul_lt_mul_of_neg_left (h j) hi]
  · rintro ⟨h0,hp⟩
    let L := (univ.filter (fun i => a i < 0)).image (fun i => rhs i / a i)
    let U := (univ.filter (fun i => 0 < a i)).image (fun i => rhs i / a i)
    have hgap (x) (hx : x ∈ L) (y) (hy : y ∈ U) : x < y := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      have h1 := (mem_filter.mp hi).2
      have h2 := (mem_filter.mp hj).2
      rw [lt_div_iff₀ h2,div_mul_eq_mul_div,div_lt_iff_of_neg h1]
      linarith [hp i j h1 h2]
    obtain ⟨c,hl,hu⟩ := separates L U hgap
    refine ⟨c, fun i => ?_⟩
    rcases lt_trichotomy (a i) 0 with hi|hi|hi
    · rw [mul_comm]
      exact (div_lt_iff_of_neg hi).mp
        (hl _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩))
    · rw [hi, zero_mul]
      exact h0 i hi
    · rw [mul_comm]
      exact (lt_div_iff₀ hi).mp
        (hu _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩))

/-- The arithmetic used in the final elimination step can remain rational,
even though the proof of equivalence takes place over ℝ. -/
theorem logarithmic_rhs (R Q : ℚ) (hr : 0 < R) (hq : 0 < Q) (m n : ℕ) :
    (m:ℝ) * (-log (R:ℝ)) + (n:ℝ) * (-log (Q:ℝ)) =
      -log ((↑(R^m * Q^n) : ℝ)) := by
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hr
  have hq' : 0 < (Q:ℝ) := by exact_mod_cast hq
  push_cast
  rw [Real.log_mul (pow_pos hr' _).ne' (pow_pos hq' _).ne',
    Real.log_pow,Real.log_pow]
  ring

theorem final_comparison (R : ℚ) (hr : 0 < R) :
    0 < -log (R:ℝ) ↔ R < 1 := by
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hr
  rw [neg_pos, Real.log_neg_iff hr']
  norm_cast


/-- A trace stores the cumulative weight at every visited vertex, so a
subwalk has weight equal to a difference of two entries. -/
def Trace (valid : V → V → A → Prop) (w : V → V → A → ℝ)
    (v : ℕ → V) (z : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ k, k < n → ∃ a, valid (v k) (v (k+1)) a ∧
    z (k+1) = z k + w (v k) (v (k+1)) a

variable {valid : V → V → A → Prop} {w : V → V → A → ℝ}

private theorem concat {v u : ℕ → V} {z y : ℕ → ℝ} {n m : ℕ}
    (h : Trace valid w v z n) (h' : Trace valid w u y m)
    (hv : v n = u 0) (hz : z n = y 0) :
    ∃ (l : ℕ → V) (r : ℕ → ℝ), Trace valid w l r (n+m) ∧
      l 0 = v 0 ∧ r 0 = z 0 ∧ l (n+m) = u m ∧ r (n+m) = y m := by
  let l k := if k < n then v k else u (k-n)
  let r k := if k < n then z k else y (k-n)
  have pre (k : ℕ) (hk : k ≤ n) : l k = v k ∧ r k = z k := by
    rcases hk.eq_or_lt with rfl|a
    · simp [l,r,hv,hz]
    · simp [l,r,a]
  have post (k : ℕ) (hk : n ≤ k) : l k = u (k-n) ∧ r k = y (k-n) := by
    simp [l,r,not_lt.mpr hk]
  refine ⟨l,r,?_,(pre 0 (Nat.zero_le _)).1,(pre 0 (Nat.zero_le _)).2,?_,?_⟩
  · intro k hk
    by_cases hkn : k < n
    · rw [(pre k hkn.le).1,(pre k hkn.le).2,(pre (k+1) hkn).1,(pre (k+1) hkn).2]
      exact h k hkn
    · have hp := post k (by omega)
      have hq := post (k+1) (by omega)
      rw [hp.1,hp.2,hq.1,hq.2,show k+1-n = k-n+1 by omega]
      exact h' (k-n) (by omega)
  · simpa using (post (n+m) (by omega)).1
  · simpa using (post (n+m) (by omega)).2

private theorem to_trace {i j : V} {c : ℝ} (h : AddWalk valid w i j c) (d : ℝ) :
    ∃ (v : ℕ → V) (z : ℕ → ℝ) (n : ℕ), 0 < n ∧ Trace valid w v z n ∧
      v 0 = i ∧ z 0 = d ∧ v n = j ∧ z n = d + c := by
  induction h generalizing d with
  | edge i j a ha =>
    refine ⟨fun k => if k = 0 then i else j,
      fun k => if k = 0 then d else d + w i j a,1,by omega,?_,rfl,rfl,rfl,rfl⟩
    intro k hk
    have : k = 0 := by omega
    subst k
    exact ⟨a,ha,rfl⟩
  | join _ _ hx hy =>
    obtain ⟨v,z,n,hn,hv,a,b,c,e⟩ := hx d
    obtain ⟨u,y,m,hm,hu,f,g,hj,jy⟩ := hy (z n)
    obtain ⟨l,r,hr,h1,h2,h3,h4⟩ := concat hv hu (c.trans f.symm) g.symm
    exact ⟨l,r,n+m,by omega,hr,h1.trans a,h2.trans b,h3.trans hj,
      by rw [h4,jy,e,add_assoc]⟩

private theorem of_trace {v : ℕ → V} {z : ℕ → ℝ} {n : ℕ} (h : Trace valid w v z n)
    (hn : 0 < n) : AddWalk valid w (v 0) (v n) (z n - z 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,ha,hz⟩ := h n (Nat.lt_succ_self _)
    by_cases h0 : n = 0
    · subst n
      rw [hz, add_sub_cancel_left]
      exact .edge _ _ a ha
    · have hh := ih (fun i hi => h i (by omega)) (by omega)
      rw [hz,add_sub_right_comm]
      exact .join hh (.edge _ _ a ha)


private theorem repeat_vertex [Fintype V] {n : ℕ} (hn : Fintype.card V < n) (v : ℕ → V) :
    ∃ i j : ℕ, i < j ∧ j < n ∧ v i = v j := by
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin n => v i.val) (by simpa using hn)
  rcases lt_or_gt_of_ne hij with h|h
  · exact ⟨i.val,j.val,h,j.isLt,he⟩
  · exact ⟨j.val,i.val,h,i.isLt,he.symm⟩

/-- The finite length cutoff of Appendix O.2. Splitting a long closed walk
at repeated vertices gives two strictly shorter closed walks. -/
theorem short_walks [Fintype V] :
    (∀ i c, AddWalk valid w i i c → c < 0) ↔
      ∀ (v : ℕ → V) (z : ℕ → ℝ) (n : ℕ), 0 < n → n ≤ Fintype.card V →
        Trace valid w v z n → v 0 = v n → z n < z 0 := by
  constructor
  · intro hn v z n hp _ ht he
    have hh := of_trace ht hp
    rw [he] at hh
    exact sub_neg.mp (hn _ _ hh)
  · intro short
    have all (n : ℕ) (v : ℕ → V) (z : ℕ → ℝ) (hp : 0 < n)
        (ht : Trace valid w v z n) (he : v 0 = v n) : z n < z 0 := by
      induction n using Nat.strong_induction_on generalizing v z with
      | h n ih =>
        by_cases hn : n ≤ Fintype.card V
        · exact short v z n hp hn ht he
        obtain ⟨i,j,hij,hj,hv⟩ := repeat_vertex (lt_of_not_ge hn) v
        have sub : Trace valid w (fun k => v (i+k)) (fun k => z (i+k)) (j-i) :=
          fun k hk => ht (i+k) (by omega)
        have middle : z j < z i := by
          have sh := ih (j-i) (by omega) _ _ (by omega) sub
            (by rw [Nat.add_zero,Nat.add_sub_of_le hij.le];exact hv)
          simpa only [Nat.add_zero,Nat.add_sub_of_le hij.le] using sh
        have start : Trace valid w v z i := fun k hk => ht k (by omega)
        have finish : Trace valid w (fun k => v (j+k))
            (fun k => z (j+k) - z j + z i) (n-j) := by
          intro k hk
          obtain ⟨a,ha,ha'⟩ := ht (j+k) (by omega)
          refine ⟨a,ha,?_⟩
          dsimp only
          rw [← Nat.add_assoc,ha']
          ring
        obtain ⟨l,r,hr,h1,h2,h3,h4⟩ := concat start finish
          (by simpa using hv) (by simp)
        rw [Nat.add_sub_of_le hj.le] at h3 h4
        have other := ih (i+(n-j)) (by omega) l r (by omega) hr (h1.trans (he.trans h3.symm))
        rw [h2,h4] at other
        linarith
    intro i c h
    obtain ⟨v,z,n,hp,ht,h1,h2,h3,h4⟩ := to_trace h 0
    have hn := all n v z hp ht (h1.trans h3.symm)
    linarith

end
end Equilibrium.Elimination
