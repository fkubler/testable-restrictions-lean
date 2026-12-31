import Equilibrium.Reductions

/-! Appendix D.2. Construct the four-good market from three rankings.
Only the ordinal ranking data enter the construction. All prices are
strictly positive. -/
noncomputable section
namespace Equilibrium.Reductions.D
variable {V : Type}

structure Rankings (V : Type) where
  rank : V → Fin 3 → ℕ
  cap : V → Fin 3 → ℕ
  pos : ∀ s i, 0 < rank s i
  inject : ∀ i, Function.Injective (fun s => rank s i)
  own : ∀ s i, rank s i ≤ cap s i
  top : V → Fin 3
  last : ∀ s, rank s (top s) = cap s (top s)

namespace Rankings
variable (A : Rankings V)

def arrow (s t : V) := s ≠ t ∧ ∀ i, A.rank t i ≤ A.cap s i
def small (s : V) : ℝ := (1 + 1 / (A.rank s 0 + (1 : ℝ))) / 100

theorem small_range (s : V) : 0.01 ≤ A.small s ∧ A.small s ≤ 0.02 := by
  have a : 0 < (A.rank s 0 : ℝ) + 1 := by positivity
  have b : 1 / ((A.rank s 0 : ℝ) + 1) ≤ 1 :=
    (div_le_one a).mpr (by simp)
  unfold small
  constructor <;> linarith [one_div_pos.mpr a]

theorem small_injective : Function.Injective A.small := by
  intro s t he
  unfold small at he
  have hh : 1 / ((A.rank s 0 : ℝ)+1) = 1 / ((A.rank t 0 : ℝ)+1) := by linarith
  rw [one_div,one_div,inv_inj,add_left_inj] at hh
  exact A.inject 0 (Nat.cast_injective hh)

def part (s : V) (i : Fin 3) := contribution (A.small s) (A.rank s i) (A.cap s i)
def residual (s : V) :=
  if A.top s = 0 then 1 - A.part s 1 - A.part s 2
  else if A.top s = 1 then 1 - A.part s 0 - A.part s 2
  else 1 - A.part s 0 - A.part s 1
def coeff (s : V) (i : Fin 3) := if i = A.top s then A.residual s else A.small s

theorem small_pos (s : V) : 0 < A.small s := by linarith [(A.small_range s).1]

theorem part_range (s : V) (i : Fin 3) : 0 ≤ A.part s i ∧ A.part s i ≤ 0.02 := by
  refine ⟨?_,below (A.small_pos s).le (A.small_range s).2 (A.own s i)⟩
  have := A.small_pos s
  unfold part contribution
  positivity

theorem big (s : V) : 0.96 ≤ A.residual s ∧ A.residual s ≤ 1 := by
  have a := A.part_range s 0
  have b := A.part_range s 1
  have c := A.part_range s 2
  unfold residual
  split_ifs <;> constructor <;> linarith

theorem range (s : V) (i : Fin 3) : 0.01 ≤ A.coeff s i ∧ A.coeff s i ≤ 1 := by
  unfold coeff
  split <;> constructor <;> linarith [A.small_range s, A.big s]

theorem posC (s : V) (i : Fin 3) : 0 < A.coeff s i := by linarith [A.range s i]

def unit (s : V) (i : Fin 3) := A.coeff s i / 1000 ^ A.cap s i
def z (s : V) := A.unit s 0
def term (s t : V) (i : Fin 3) := A.unit s i * 1000 ^ A.rank t i

theorem term_eq (s t : V) (i : Fin 3) :
    A.term s t i = contribution (A.coeff s i) (A.rank t i) (A.cap s i) := by
  unfold term contribution unit
  rw [div_mul_eq_mul_div]

theorem term_pos (s t : V) (i : Fin 3) : 0 < A.term s t i := by
  have := A.posC s i
  unfold term unit
  positivity

theorem top_eq (s : V) : A.term s s (A.top s) = A.residual s := by
  rw [A.term_eq,A.last,contribution,mul_div_cancel_right₀ _ (by positivity)]
  simp [coeff]

theorem same (s : V) (i : Fin 3) (h : i ≠ A.top s) : A.term s s i = A.part s i := by
  rw [A.term_eq]; simp [coeff,h,part]

theorem bill (s : V) : A.term s s 0 + A.term s s 1 + A.term s s 2 = 1 := by
  have h := A.top_eq s
  have f := A.same s
  rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) (A.top s) with e|e|e
  · rw [e] at h f
    rw [h,f 1 (by decide),f 2 (by decide)]
    simp [residual,e]; ring
  · rw [e] at h f
    rw [h,f 0 (by decide),f 2 (by decide)]
    rw [residual,if_neg (by omega),if_pos e]; ring
  · rw [e] at h f
    rw [h,f 0 (by decide),f 1 (by decide)]
    rw [residual,if_neg (by omega),if_neg (by omega)]; ring

theorem z_bounds (s : V) : 0 < A.z s ∧ A.z s ≤ 0.001 := by
  have h := A.posC s 0
  have h1 : 1 ≤ A.cap s 0 := (A.pos s 0).trans_le (A.own s 0)
  have he := pow_le_pow_right₀ (a := (1000:ℝ)) (by norm_num) h1
  unfold z unit
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr
    (by rw [pow_one] at he; linarith [A.range s 0])⟩

theorem z_injective : Function.Injective A.z := by
  have mono {s t : V} (h : A.cap s 0 < A.cap t 0) : A.z t < A.z s := by
    have e := dear_one (A.range s 0).1 h
    unfold contribution at e
    unfold z unit
    rw [div_lt_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div]
    linarith [A.range t 0]
  intro s t he
  rcases lt_trichotomy (A.cap s 0) (A.cap t 0) with h|h|h
  · exact (ne_of_lt (mono h) he.symm).elim
  · unfold z unit at he
    rw [h] at he
    have hc := (div_left_inj' (show (1000:ℝ)^A.cap t 0 ≠ 0 by positivity)).mp he
    unfold coeff at hc
    split_ifs at hc with hs ht ht
    · have a := A.last s
      have b := A.last t
      rw [← hs] at a
      rw [← ht] at b
      exact A.inject 0 (a.trans (h.trans b.symm))
    · linarith [A.big s,A.small_range t]
    · linarith [A.big t,A.small_range s]
    · exact A.small_injective hc
  · exact (ne_of_lt (mono h) he).elim


theorem discounted {s t : V} (h : A.arrow s t) :
    A.term s t 0 + A.term s t 1 + A.term s t 2 ≤ 0.041 := by
  have special : A.term s t (A.top s) ≤ 0.001 := by
    let i := A.top s
    have lt : A.rank t i < A.cap s i := lt_of_le_of_ne (h.2 i) (fun e =>
      h.1 (A.inject i ((A.last s).trans e.symm)))
    have hpow : (1000 : ℝ) ^ A.rank t i * 1000 ≤ 1000 ^ A.cap s i := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) lt
    change A.term s t i ≤ _
    rw [A.term_eq, contribution, div_le_iff₀ (by positivity)]
    linarith only [hpow,mul_le_mul_of_nonneg_right (A.range s i).2
      (show 0 ≤ (1000:ℝ)^A.rank t i by positivity)]
  have others (i) (hi : i ≠ A.top s) : A.term s t i ≤ 0.02 := by
    rw [A.term_eq,coeff, if_neg hi]
    exact below (A.small_pos s).le (A.small_range s).2 (h.2 i)
  rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) (A.top s) with e|e|e
  · rw [e] at special others
    linarith [others 1 (by decide),others 2 (by decide)]
  · rw [e] at special others
    linarith [others 0 (by decide),others 2 (by decide)]
  · rw [e] at special others
    linarith [others 0 (by decide),others 1 (by decide)]

theorem expensive {s t : V} (ne : s ≠ t) (h : ¬ A.arrow s t) :
    1 < A.term s t 0 + A.term s t 1 + A.term s t 2 := by
  have ht : ¬ ∀ i, A.rank t i ≤ A.cap s i := fun hh => h ⟨ne,hh⟩
  push_neg at ht
  obtain ⟨i,hi⟩ := ht
  have ge : 10 ≤ A.term s t i := by
    rw [A.term_eq]
    exact dear_one (A.range s i).1 hi
  fin_cases i <;> simp only [Fin.reduceFinMk] at ge <;>
    linarith [A.term_pos s t 0,A.term_pos s t 1,A.term_pos s t 2]

def vec (a b c d : ℝ) : Bundle := fun i =>
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

def prices (s : V) := vec (A.z s) (A.unit s 1) (A.unit s 2) (1 - A.z s + (A.z s)^2)
def first (s : V) := vec (1000 ^ A.rank s 0) (1000 ^ A.rank s 1) (1000 ^ A.rank s 2) 0
def second (s : V) := vec ((1-2*A.z s)/(1-(A.z s)^2)) 0 0 (1/(1-(A.z s)^2))

theorem first_bill (s t : V) : cost (A.prices s) (A.first t) =
    A.term s t 0 + A.term s t 1 + A.term s t 2 := by
  unfold cost
  change _ + (1 - A.z s + A.z s ^ 2) * 0 = _
  rw [mul_zero,add_zero]
  rfl

theorem second_bill (s t : V) : cost (A.prices s) (A.second t) =
    1 + (A.z s - A.z t)^2 / (1 - A.z t ^ 2) := by
  have ht := A.z_bounds t
  unfold cost
  change A.z s * ((1-2*A.z t)/(1-(A.z t)^2)) + A.unit s 1*0 + A.unit s 2*0 +
    (1-A.z s+(A.z s)^2)*(1/(1-(A.z t)^2)) = _
  rw [mul_zero,mul_zero,add_zero,add_zero]
  exact parabola (by nlinarith [ht.1,ht.2])

theorem positive (s : V) (i : Fin 4) : 0 < A.prices s i := by
  have hu (j : Fin 3) : 0 < A.unit s j := div_pos (A.posC s j) (by positivity)
  have he := (A.z_bounds s).2
  unfold prices vec
  split_ifs
  · exact hu _
  · exact hu _
  · exact hu _
  · linarith [sq_nonneg (A.z s)]

def economy : Market A.arrow where
  p := A.prices
  Cb := A.first
  Db := A.second
  p_nonneg s i := (A.positive s i).le
  c_nonneg := by
    intro s i
    unfold first vec
    split_ifs <;> positivity
  d_nonneg := by
    intro s i
    obtain ⟨a,b⟩ := A.z_bounds s
    have h : 0 < 1 - A.z s ^ 2 := by nlinarith
    have h' : 0 < 1 - 2 * A.z s := by linarith
    unfold second vec
    split_ifs <;> positivity
  c4 _ := rfl
  d2 _ := rfl
  d3 _ := rfl
  ownC s := (A.first_bill s s).trans (A.bill s)
  ownD s := by rw [A.second_bill]; simp
  cheap s t h := (A.first_bill s t).trans_le (A.discounted h)
  dear s t ne h := (A.expensive ne h).trans_eq (A.first_bill s t).symm
  separate := by
    intro s t h
    rw [A.second_bill]
    have hn : A.z s - A.z t ≠ 0 := sub_ne_zero.mpr (fun he => h (A.z_injective he))
    obtain ⟨a,b⟩ := A.z_bounds t
    exact lt_add_of_pos_right _ (div_pos (sq_pos_of_ne_zero hn) (by nlinarith))
  first s t := (separating_bounds (A.z_bounds s).1 (A.z_bounds s).2
    (A.z_bounds t).1 (A.z_bounds t).2).1
  fourth s t := (separating_bounds (A.z_bounds s).1 (A.z_bounds s).2
    (A.z_bounds t).1 (A.z_bounds t).2).2

/-- The economic part of Theorem 3. Every ranking certificate satisfying
the stated purely combinatorial conditions yields an actual four-good
economy with unit incomes. -/
theorem four_goods {R : V → V → Prop} (level : V → ℕ)
    (sub : ∀ a b, R a b → A.arrow a b)
    (drop : ∀ a b, A.arrow a b → ¬ R a b → level b < level a)
    (rise : ∀ a b, R a b → level a < level b → R b a) :
    (∃ x, Feasible A.economy x ∧ GARP A.economy x) ↔ Colorable R := by
  rw [market_iff]
  exact exists_congr (expansion_iff level sub drop rise)

end Rankings
end Equilibrium.Reductions.D
