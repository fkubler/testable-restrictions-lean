import Equilibrium.Afriat
import Equilibrium.Lines
import Mathlib.Analysis.Convex.Function

/-! Proposition 1 in normalized line coordinates. Prices are supplied as
p(t) = p₀ + q(t) v. The sign of the projected coordinate is unrestricted. -/
noncomputable section
namespace Equilibrium.Projection

variable {G T : Type*} [Fintype G]

def dot (p : G → ℝ) : (G → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, p i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    change (∑ i, p i * (a * x i)) = a * ∑ i, p i * x i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem cont (p : G → ℝ) : Continuous (dot p) :=
  continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_apply j))

def box (p w : G → ℝ) (m : ℝ) : Set (G → ℝ) :=
  Set.Icc 0 w ∩ {x | dot p x = m}

theorem box_nonempty {p w : G → ℝ} (hw : 0 ≤ w) {m : ℝ} (hm : 0 ≤ m)
    (ht : m ≤ dot p w) : (box p w m).Nonempty := by
  by_cases h : dot p w = 0
  · have hm' : m = 0 := by linarith
    exact ⟨0,⟨le_rfl,hw⟩,by simp [hm']⟩
  have hp := lt_of_le_of_ne (hm.trans ht) (Ne.symm h)
  let a := m / dot p w
  have ha : 0 ≤ a := div_nonneg hm hp.le
  have ha' : a ≤ 1 := (div_le_one hp).mpr ht
  refine ⟨a • w, ⟨fun i => mul_nonneg ha (hw i),
    fun i => mul_le_of_le_one_left (hw i) ha'⟩, ?_⟩
  change dot p (a • w) = m
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h]

/-- Endpoints are attained, and every intervening value has a lift. -/
theorem interval (v p w : G → ℝ) (m : ℝ) (h : (box p w m).Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ ∀ z, (a ≤ z ∧ z ≤ b) ↔ ∃ x ∈ box p w m, dot v x = z := by
  have hc : IsCompact (box p w m) :=
    isCompact_Icc.inter_right (isClosed_eq (cont p) continuous_const)
  have convex : Convex ℝ (box p w m) := by
    intro x hx y hy a b ha hb he
    have bounds : a • x + b • y ∈ Set.Icc (0 : G → ℝ) w := by
      constructor
      · intro g
        exact add_nonneg (mul_nonneg ha (hx.1.1 g)) (mul_nonneg hb (hy.1.1 g))
      · intro g
        change a * x g + b * y g ≤ w g
        calc
          _ ≤ a * w g + b * w g := add_le_add
            (mul_le_mul_of_nonneg_left (hx.1.2 g) ha)
            (mul_le_mul_of_nonneg_left (hy.1.2 g) hb)
          _ = w g := by rw [← add_mul,he,one_mul]
    refine ⟨bounds, ?_⟩
    change dot p (a • x + b • y) = m
    rw [map_add,map_smul,map_smul,show dot p x = m from hx.2,
        show dot p y = m from hy.2,smul_eq_mul,smul_eq_mul,← add_mul,he,one_mul]
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn h (cont v).continuousOn
  obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn h (cont v).continuousOn
  refine ⟨dot v x,dot v y,isMinOn_iff.mp hmin y hy, fun z => ⟨?_,?_⟩⟩
  · intro hz
    exact (convex.linear_image (dot v)).ordConnected.out
      (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy) hz
  · rintro ⟨a,ha,rfl⟩
    exact ⟨isMinOn_iff.mp hmin a ha, isMaxOn_iff.mp hmax a ha⟩

structure Data (T G : Type*) [Fintype G] where
  p : T → G → ℝ
  w : T → G → ℝ
  A : T → ℝ
  B : T → ℝ
  base : G → ℝ
  v : G → ℝ
  q : T → ℝ
  line : ∀ i g, p i g = base g + q i * v g
  supplies : ∀ i, 0 ≤ w i
  incomeA : ∀ i, 0 ≤ A i
  incomeB : ∀ i, 0 ≤ B i
  balance : ∀ i, A i + B i = dot (p i) (w i)

namespace Data
variable (D : Data T G)

def revealed : Prop :=
  ∃ x : T → G → ℝ, (∀ t, x t ∈ box (D.p t) (D.w t) (D.A t)) ∧
    GARP (fun i j => dot (D.p i) (x j)) ∧
    GARP (fun i j => dot (D.p i) (D.w j - x j))

def lines (lo hi : T → ℝ) : Lines T :=
  ⟨D.q,D.A,D.B,fun t => dot D.v (D.w t),lo,hi⟩

theorem cost (i : T) (x : G → ℝ) :
    dot (D.p i) x = dot D.base x + D.q i * dot D.v x := by
  change (∑ g, D.p i g * x g) =
    (∑ g, D.base g * x g) + D.q i * ∑ g, D.v g * x g
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ => by rw [D.line]; ring

theorem represent {x : T → G → ℝ} {u : T → ℝ}
    (hx : ∀ t, x t ∈ box (D.p t) (D.w t) (D.A t)) (hu : ∀ t, dot D.v (x t) = u t) :
    (fun i j => dot (D.p i) (x j)) = cross D.q D.A u ∧
    (fun i j => dot (D.p i) (D.w j - x j)) =
      cross D.q D.B (fun j => dot D.v (D.w j) - u j) := by
  constructor <;> funext i j <;> unfold cross
  · have h : dot (D.p j) (x j) = D.A j := (hx j).2
    rw [D.cost, hu] at h
    rw [D.cost,hu]; linarith
  · have h : dot (D.p j) (D.w j - x j) = D.B j := by
      rw [map_sub,show dot (D.p j) (x j) = D.A j from (hx j).2,← D.balance]
      ring
    rw [D.cost,map_sub (dot D.v),hu] at h
    rw [D.cost,map_sub (dot D.v),hu]; dsimp only; linarith

/-- Proposition 1. This includes rank one by setting the direction to zero. -/
theorem proposition1 [Fintype T] :
    ∃ lo hi : T → ℝ, (∀ t, lo t ≤ hi t) ∧
      (∀ t z, (lo t ≤ z ∧ z ≤ hi t) ↔
        ∃ x ∈ box (D.p t) (D.w t) (D.A t), dot D.v x = z) ∧
      ((D.lines lo hi).graph.accepts ↔ D.revealed) := by
  have ne (t : T) := box_nonempty (p := D.p t) (D.supplies t) (D.incomeA t)
    (by rw [← D.balance]; exact le_add_of_nonneg_right (D.incomeB t))
  choose lo hi h using fun t => interval D.v (D.p t) (D.w t) (D.A t) (ne t)
  refine ⟨lo,hi,fun t => (h t).1,fun t => (h t).2,?_⟩
  rw [Lines.graph_iff]
  constructor
  · rintro ⟨u,hu,ha,hb⟩
    choose x hx hv using fun t => ((h t).2 (u t)).mp (hu t)
    obtain ⟨ea,eb⟩ := D.represent hx hv
    refine ⟨x,hx,?_,?_⟩
    · rw [ea]; exact ha
    · rw [eb]; exact hb
  · rintro ⟨x,hx,ha,hb⟩
    let u := fun t => dot D.v (x t)
    obtain ⟨ea,eb⟩ := D.represent (u := u) hx (fun _ => rfl)
    rw [ea] at ha
    rw [eb] at hb
    exact ⟨u, fun t => ((h t).2 _).mpr ⟨x t,hx t,rfl⟩, ha, hb⟩

end Data
end Equilibrium.Projection
